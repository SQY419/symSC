// Parallel regression runner.  Cases are distributed round-robin so that the
// few slow limit/solve cases do not all land in one worker.
const fs = require('fs');
const os = require('os');
const path = require('path');
const osTmp = require('os').tmpdir;
const { spawn } = require('child_process');

const sb3 = process.argv[2];
const casesFile = process.argv[3];
const expectedFile = process.argv[4];
const cases = fs.readFileSync(casesFile, 'utf8').split(/\r?\n/).filter((x, i, a) => !(i === a.length - 1 && x === ''));
const expected = fs.existsSync(expectedFile)
  ? fs.readFileSync(expectedFile, 'utf8').split(/\r?\n/).filter((x, i, a) => !(i === a.length - 1 && x === ''))
  : null;
const jobs = Math.max(1, Math.min(parseInt(process.env.JOBS || '4', 10) || 4, cases.length));
const worker = path.join(__dirname, 'run_vm_worker.js');
const dir = fs.mkdtempSync(path.join(osTmp(), 'symsc-reg-'));
const chunks = Array.from({ length: jobs }, () => []);
for (let i = 0; i < cases.length; i++) chunks[i % jobs].push({ index: i, case: cases[i] });

function runChunk(chunk, j) {
  return new Promise((resolve) => {
    const chunkFile = path.join(dir, 'chunk' + j + '.json');
    const outFile = path.join(dir, 'out' + j + '.json');
    fs.writeFileSync(chunkFile, JSON.stringify(chunk));
    const child = spawn(process.execPath, [worker, sb3, chunkFile, outFile], { stdio: ['ignore', 'ignore', 'pipe'] });
    let err = '';
    child.stderr.on('data', d => { err += d.toString(); });
    child.on('close', () => {
      let data = null;
      try { data = JSON.parse(fs.readFileSync(outFile, 'utf8')); } catch (e) {}
      resolve({ data, err });
    });
  });
}

(async () => {
  const t0 = Date.now();
  const parts = await Promise.all(chunks.map((c, j) => runChunk(c, j)));
  const actual = new Array(cases.length);
  for (const part of parts) {
    if (!part.data || part.data.error) {
      process.stdout.write('WORKER_FAIL: ' + (part.data && part.data.error || part.err) + '\n');
      process.exit(1);
    }
    part.data.jobs.forEach((index, k) => { actual[index] = part.data.results[k]; });
  }
  if (!expected) {
    process.stdout.write(JSON.stringify(actual, null, 2) + '\n');
    process.exit(0);
  }
  let fail = 0;
  const n = Math.max(cases.length, actual.length, expected.length);
  for (let i = 0; i < n; i++) {
    if (actual[i] !== expected[i]) {
      fail++;
      process.stdout.write(`FAIL #${i + 1}: ${cases[i]}\n  expected: ${JSON.stringify(expected[i])}\n  actual  : ${JSON.stringify(actual[i])}\n`);
    }
  }
  process.stdout.write(`${n - fail}/${n} passed (${jobs} workers, ${((Date.now() - t0) / 1000).toFixed(1)}s)\n`);
  process.exit(fail ? 1 : 0);
})().catch(e => {
  process.stdout.write(String(e && e.stack || e) + '\n');
  process.exit(1);
});
