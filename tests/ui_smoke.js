const fs = require('fs');
const VM = require('scratch-vm');
console.log = () => {}; console.warn = () => {}; console.error = () => {};
const output = (s) => process.stdout.write(s + '\n');
const vm = new VM();
let questionOpen = false;
let pendingAnswer = null;
let stamps = 0;
function answerNext(a) {
  pendingAnswer = a;
  if (questionOpen) {
    const x = pendingAnswer; pendingAnswer = null; questionOpen = false;
    vm.runtime.emit('ANSWER', x);
  }
}
function getList(target, name) {
  return Object.values(target.variables).find(v => v.type === 'list' && v.name === name);
}
async function waitFor(fn, ms, label) {
  const end = Date.now() + ms;
  while (Date.now() < end) {
    const v = fn();
    if (v) return v;
    await new Promise(r => setTimeout(r, 25));
  }
  throw new Error('timeout: ' + label);
}
const cases = [
  ['1+1', '2'], ['diff(5^x)', 'ln(5)*5^x'], ['sqrt(0)', '0'], ['sqrt(8)', '2*sqrt(2)'],
  ['sqrt(x)^4', 'x^2'], ['0', '0'], ['1/0', 'oo'], ['gcd(x^3+y^3,x^5+y^5)', 'x + y'],
  ['simplify((x^3+y^3)/(x^5+y^5))', '(x^2 + y^2 - x*y)/(x^4 + y^4 - x^3*y - x*y^3 + x^2*y^2)'],
  ['simplify(((x+y+z)^2)/((x+y+z)^3))', '1/(x + y + z)'], ['limit((1+1/x)^x,x,oo)', 'e'],
  ['sin(pi/6)', '1/2'], ['texpand(sin(x+y))', 'sin(x)*cos(y) + sin(y)*cos(x)'],
  ['trigcos(sin(x)^2)', '-cos(x)^2 + 1'],
  ['factor(x^4-1)', '(x^2 + 1)*(x - 1)*(x + 1)'],
  ['sum(x,x,1,a)', '1/2*a^2 + 1/2*a'],
  ['sum(x^5,x,1,100000)', '166671666708333333332500000000'],
  ['solve(x^6-3=0,x)', '{-3^(1/6), 3^(1/6)}'],
  ['integrate(x^2,x)', '1/3*x^3'],
  ['integrate(ln(ln(x))/x,x)', 'ln(ln(x))*ln(x) - ln(x)'],
  ['integrate(x/(1-x)^3,x)', '(x - 1/2)/(x^2 - 2*x + 1)'],
  ['integrate(1/(1+x^3),x)', '(-1/6*sqrt(3)*ln(x^2 - x + 1) + 1/3*sqrt(3)*ln(abs(x + 1)) + atan((2*x)/sqrt(3) - 1/sqrt(3)))/sqrt(3)'],
  ['integrate(1/(x^2-1),x)', '-1/2*ln(abs(x + 1)) + 1/2*ln(abs(x - 1))'],
  ['limit(((2*x+3)/(2*x+1))^(x+1),x,oo)', 'e'],
  ['limit((2/pi*atan(x))^x,x,oo)', 'e^(-2/pi)'],
  ['limit(sin(x)^tan(x),x,pi/2)', '1'],
  ['simplify(limit(((a^x+b^x+c^x)/3)^(1/x),x,0))', 'a^(1/3)*b^(1/3)*c^(1/3)'],
  ['sum(2^x,x,a,b)', '-2^a + 2^(b + 1)'],
  ['sum(x*2^x,x,0,n)', '-(n + 1)*2^(n + 1) + 2^(n + 2)*n + 2'],
  ['lsolve([[1,1,3],[1,-1,1]])', '{2, 1}'],
  ['3x', '3*x'],
  ['(2+x)(3+x)', 'x^2 + 5*x + 6'],
  ['isprime(97)', 'True'],
  ['ifactor(360)', '2^3*3^2*5'],
  ['powmod(2,10,1000)', '24'],
  ['e^100', 'e^100'],
  ['ifactor(0)', '0'],
  ['sin(pi)', '0'],
  ['tan(pi)', '0'],
  ['approx(e^10000)', '8.806818225646e4342'],
  ['simplify(1/(1+sqrt(2))^50)', '-4866752642924153522*sqrt(2) + 6882627592338442563'],
  ['hold(1+1)', '1+1'],
  ['integrate(sin(x^2),x)', 'integrate(sin(x^2),x)'],
  ['csc(x)', '1/sin(x)'],
  ['cot(pi/2)', '0'],
  ['integrate(x^(1/3),x)', '3/4*x^(4/3)'],
  ['integrate(sqrt(1/x),x)', '2*sqrt(x)'],
  ['foo([2/3])', 'foo([2/3])'],
  ['diff(x^2,x=2)', '4'],
  ['diff(x^3,x,2)', '6*x'],
  ['diff(x^2,x=a)', '2*a'],
  ['integrate(1/(x*sqrt(x)),x)', '-2/x^(1/2)'],
  ['integrate(x*sqrt(x),x)', '2/5*x^(5/2)'],
  ['sqrt(4-2*sqrt(3))', 'sqrt(3) - 1'],
  ['sqrt(2-sqrt(3))', '-1/2*sqrt(2) + 1/2*sqrt(6)'],
  ['{x/y, x/z}', '{x/y, x/z}'],
  ['integrate(x^a,x)', '(x^(a + 1))/(a + 1)'],
  ['diff(1/x)', '-1/x^2'],
  ['integrate(2^x,x)', '(2^x)/ln(2)'],
  ['ln(1/a)', 'ln(1/a)'],
  ['log(1/a)', 'log(1/a)'],
  ['simplify(log(1/a)+log(a))', 'log(1/a) + log(a)'],
  ['10%3', '1'],
  ['mod(10,3)', '1'],
  ['mod(2^64+1,3)', '2'],
  ['x%x', '0'],
  ['x%2', '错误：mod 需要整数参数'],
  ['mod(1)', '错误：mod 需要 2 个参数'],
  ['series(sin(x),x=1,3)', '-1/6*(x - 1)^3*cos(1) - 1/2*(x - 1)^2*sin(1) + (x - 1)*cos(1) + sin(1)'],
  ['simplify(series(sin(x),x=0,10))', '1/362880*x^9 - 1/5040*x^7 + 1/120*x^5 - 1/6*x^3 + x'],
  ['eval(hold(1+1))', '2'],
  ['eval(2/3)', '2/3'],
  ['eval(x+1)', 'x + 1'],
  ['subst(integrate(1/(1+x^3)),x=1)', '(1/3*sqrt(3)*ln(2) + 1/6*pi)/sqrt(3)'],
  ['simplify(lsolve([[1,1,3],[1,-1,1]]))', '{2, 1}'],
  ['unlimit()', 'True'],
  ['(1+sqrt(5))^100', '224516670705097399648593150007073235371296397721600*sqrt(5) + 502034537778533424710689240696871217435620069605376'],
  ['texpand(sin(3*x))', '-sin(x)^3 + 3*sin(x)*cos(x)^2'],
  ['texpand(tan(4*x))', '(-4*tan(x)^3 + 4*tan(x))/(tan(x)^4 - 6*tan(x)^2 + 1)'],
  ['trigcos(sin(x)^4)', '-1/2*cos(2*x) + 1/8*cos(4*x) + 3/8'],
  ['approx((1+sqrt(5))^40)', '2.5159698737545e20'],
  ['approx(10^20*sqrt(5))', '2.2360679774998e20'],
  ['.333333333333333333', '333333333333333333/1000000000000000000'],
  ['series(1/sin(x)^2-1/x^2,x=0,4)', '2/189*x^4 + 1/15*x^2 + 1/3'],
  ['series(sin(x)/x,x=0,4)', '1/120*x^4 - 1/6*x^2 + 1'],
  ['series(1/x,x=0,3)', '1/x'],
  ['limit(x*(x*(exp(1/x)-1)-1),x,oo)', '1/2'],
  ['limit(x*(exp(1/x)-1),x,oo)', '1'],
  ['limit((sin(tan(x)) - tan(sin(x))) / x^7, x, 0)', '-1/30']
];
vm.loadProject(fs.readFileSync(process.argv[2])).then(async () => {
  const runtime = vm.runtime;
  runtime._primitives.pen_stamp = () => { stamps++; };
  runtime._primitives.pen_clear = () => {};
  const target = runtime.targets.find(t => t.getName() === 'main');
  const stage = runtime.targets.find(t => t.getName() === 'Stage');
  runtime.on('QUESTION', () => {
    questionOpen = true;
    if (pendingAnswer !== null) {
      const x = pendingAnswer; pendingAnswer = null; questionOpen = false;
      setTimeout(() => runtime.emit('ANSWER', x), 20);
    }
  });
  vm.start();
  answerNext(cases[0][0]);
  vm.greenFlag();
  const results = getList(target, 'results');
  const terminal = getList(stage, 'term_lines');
  const mathlines = getList(stage, 'term_math');
  await waitFor(() => terminal.value.some(v => String(v).startsWith('symSC build ')), 10000, 'banner');
  await waitFor(() => stamps > 0, 5000, 'banner stamps');
  for (let i = 0; i < cases.length; i++) {
    const [input, expected] = cases[i];
    const mathBefore = mathlines ? mathlines.value.length : 0;
    await waitFor(() => results.value.length === 1 && String(results.value[0]) === expected, 60000, input + ' result');
    const isErr = expected.startsWith('错误：');
    await waitFor(() => isErr
      ? terminal.value.map(String).some(v => v.startsWith('Error: '))
      : (terminal.value.map(String).join('').includes('= ' + expected) || (mathlines && mathlines.value.length > mathBefore)), 5000, input + ' terminal');
    output('case ' + (i + 1) + ': ' + results.value[0]);
    if (i + 1 < cases.length) {
      await new Promise(r => setTimeout(r, 300));
      answerNext(cases[i + 1][0]);
    }
  }
  const lastErr = terminal.value.map(String).filter(v => v.startsWith('Error: ')).pop() || '';
  if (!lastErr.includes("mod expects 2 arguments")) {
    throw new Error('concrete error text missing, got: ' + lastErr);
  }
  output('error line: ' + lastErr);
  await waitFor(() => stamps > 0, 5000, 'stamp calls');
  const history = getList(target, 'history');
  output('history: ' + history.value.length);
  output('UI_SMOKE_OK');
  process.exit(0);
}).catch(e => { output('UI_SMOKE_FAIL: ' + e.message); process.exit(1); });
