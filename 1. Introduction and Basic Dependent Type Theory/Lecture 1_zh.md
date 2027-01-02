# 1. 引言与依赖类型论基础

```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
```


## 1.1 Section 与 Namespace

在深入正式内容之前，我们首先需要组织 Lean 代码的工具。`section` 管理局部假设及其作用域，`namespace` 管理名字以避免冲突。它们是我们会反复使用的基础设施。

`section`

- 控制诸如 `variable` 这类局部假设的作用域。
- 在 section 内部，`variable` 会被自动添加为定义和定理的参数。
- 当 section 结束时，这些变量就消失了。
- `section` 不改变名字，它管理的是局部上下文。

`namespace`

- 控制常量的命名。
- 写在 `namespace Foo` 里的定义得到全名 `Foo.bar`。
- 当不同的人定义了相同的短名字时，它可以防止名字冲突。
- `namespace` **不会**自动添加参数。
- `open Foo` 把 `Foo` 里的名字引入当前作用域，于是你可以写 `bar` 而不是 `Foo.bar`。

下面是一些例子：

```lean
namespace MyNat
def double (x : Nat) : Nat := 2 * x
end MyNat

#check MyNat.double
#check double

open MyNat
#check double

section A
variable (a : ℕ)
#check a
theorem test : a = a := by rfl
#check test
end A

#check test
#check a
```

## 1.2 项、类型与宇宙

### 1.2.1 简单类型

Lean 里的每个表达式都有类型。这台机器对类型非常执着。我们先定义几个基本的项，用 `#check` 检查它们的类型。

```lean
-- m 是一个自然数（类型：Nat）
def m : Nat := 1

-- b1 和 b2 是布尔值（类型：Bool）
/-
`Bool` 是一个恰好有两个构造子的归纳类型：
 `true` 和 `false`。
 与 `Prop`（管辖数学命题）不同，
 `Bool` 是用于计算的。
-/
def b1 : Bool := true
def b2 : Bool := false

#check m
#check b1

-- Bool 上的逻辑运算（&& 表示 AND，|| 表示 OR）
#check b1 && b2
#check b1 || b2
```

`#eval` 迫使机器*计算*出值，而不只是检查类型。

```lean
#eval m + 2
#eval b1 && b2
```

在 Lean 里，`P : Prop` 表示一个命题。  
`Prop` 关心的是证明是否存在，而不是我们能否计算出它的真值。

Lean 的基础逻辑是构造性的：它**不**假设排中律（`P ∨ ¬ P`）。  
采纳排中律（经典逻辑）并**不会**给我们一个判定 `P` 的算法。

所谓「没有算法」是什么意思？  
并不存在一个统一的、机械的过程，保证在有限步内终止：  
给定命题的输入，该过程总能输出 true 或 false。

`Decidable P` 意味着存在针对 `P` 的可计算判定过程，返回 true 或 false。  
`decide` tactic 会寻找一个 Decidable 实例，并运行该过程来关闭目标。

```lean
example : 3 < 5 := by decide

example : ∃ n : ℕ, n > 100 ∧ n % 7 = 0 := by decide
```

### 1.2.2 函数类型与积类型

类型本身也可以被构造。这里我们看到函数类型（`→`）和积类型（`×`）。

```lean
#check Nat → Nat
#check Nat × Nat

-- 应用函数
#eval Nat.succ m
#eval Nat.add 5 2

-- 访问序对的分量
#check (5, 9).1
#check (5, 9).2
```

### 1.2.3 类型作为对象

Lean 里有 3 层：

1. 项（Term）：对象、元素、证明。例如 `5`、`Nat`、`h : P`
2. 类型（Type）：项的集合／分类。例如 `ℕ`、`Prop`、`Bool`
3. Sort（也称宇宙 Universe）：「类型的类型」。
   - `Sort u` 是一般形式。
   - `Prop` = `Sort 0`：命题的宇宙
   - `Type u` = `Sort (u + 1)`：数据类型的宇宙

层级：

`Prop : Type 0`（简写为 `Type`）  
`Type 0 : Type 1`  
`Type 1 : Type 2`  
`Type 2 : Type 3`  
...  
`Sort u : Sort (u + 1)`

为什么需要这种分层的层级？  
为了避开罗素悖论：不能存在一个包含自身的「所有类型的类型」。

下面是一些例子：

```lean
#check Nat
#check Bool
#check Prop
#check Sort 0

#check Type
#check Sort 1

#check Type 1
#check Sort 2
```

## 1.3 函数

### 1.3.1 一元函数

我们从最简单的 `函数` 类型开始。回顾数学里函数的定义：  
给定两个集合 `A` 和 `B`，从 `A` 到 `B` 的函数 `f` 把每个元素 `a ∈ A` 对应到唯一的元素 `f (a) ∈ B`。记作 `f : A → B`。  
提示：可以用 `\to` 打出 `→`。

Lean 里的情形类似。给定两个类型 `α` 和 `β`，从 `α` 到 `β` 的 `函数类型` 记作 `α → β`，意思是：任何类型为 `α` 的项，都可以通过该类型的函数映射为一个类型为 `β` 的项。

我们需要补充的词汇：

- 显式参数 `(x : A)`：调用函数时必须手动提供这个参数。
- 隐式参数 `{x : A}`：Lean 会尝试从上下文自动推断这个参数。大多数时候你不用写出来。如果想显式给出，使用 `@`。

```lean
variable (α β : Type)
variable (a : α)
variable (f : α → β)
```

柯里化（我们会在 1.3.2 节详细讨论）：  
在这个阶段，Lean 里所有本原函数都**只**接受一个参数。  
当我们写 `β → α → β` 时，它被解析为 `β → (α → β)`。  
函数先接受第一个输入，然后返回一个等待第二个输入的新函数。

```lean
#check α → β  -- `α → β` 是从 α 到 β 的所有函数组成的**类型**
#check f      -- `f` 是一个**项**
#check f a    -- `f a` 是把 f 作用到 a 之后得到的**项**
```

但如何构造一个函数呢？到目前为止我们只有函数类型。

在数学里，`f : ℕ → ℝ, n ↦ sin n`。  
我们从定义域引入一个任意元素 `n`，然后给出输出的公式。  
`↦` 表示「映射到」，用 `\mapsto` 打出。

Lean 的做法一样：我们使用 lambda 抽象 `fun` / `λ`。  
`fun n => body`：引入一个绑定变量 `n`，然后写出结果的表达式。  
`λ` 只是 `fun` 的简写。

实际上，这里的 `fun` / `λ` 直接来自 *λ 演算*。  
λ 演算由 Church 发明，是研究函数的形式系统。  
λ 演算里的 `λ x . M` 表示：一个接受 `x` 并返回 `M` 的函数。

但有一个区别：  
普通的*无类型 λ 演算*没有类型。  
Lean 使用*带类型的 λ 演算*（还带依赖类型）。  
Lean 里每个 lambda 项都有类型。

总结：`=>` ↔ `↦`，`fun` ↔ `λ`。

下面是定义函数的几种不同形式：

```lean
def g  : Nat → Nat := fun n => n * 2
def g₀ : Nat → Nat := fun (n : Nat) => n * 2
def g₁ := fun n => n * 2
def g₂ : Nat → Nat := fun n ↦ n * 2
def g₃ : Nat → Nat := λ n => n * 2

#check g
#check g 1
#eval g 1
```

回到显式参数与隐式参数，展示二者的区别：

```lean
def h_explicit (α β : Type) (b : β) (a : α) : β := b
def h_implicit {α β : Type} (b : β) (a : α) : β := b

#check h_explicit
#check h_implicit
```

### 1.3.2 多元函数

先从含 `2` 个变量的函数说起。  
在数学里，二元函数通常指映射 `f : A × B → C`，  
其中 `A, B` 和 `C` 是某些集合，`A × B` 是 `A` 与 `B` 的笛卡尔积，  
即所有有序对 `(a,b)`（`a ∈ A` 且 `b ∈ B`）构成的集合。  
在 Lean 里也可以这样做：

```lean
variable (γ : Type)
variable (f' : α × β → γ)
-- 这叫*未柯里化（uncurried）*函数。
```

那么 Lean 里更好的方案是什么？看一个更具体的例子：  
`f : Nat × Nat → Nat, (m , n) ↦ m * n`  
如果我们*固定第一个变量*，换句话说，  
*第一个坐标的值被确定*（设第一个坐标为 `3`），  
就得到一个一元函数：`f3 : Nat → Nat, n ↦ 3 * n`。  
现在，由于 `3` 可以替换成任意自然数 `n`，  
我们实际上得到一个从 `Nat` 到 `Nat → Nat` 的函数，即：

```lean
#check Nat → (Nat → Nat)
```

这叫*柯里化（curried）*&#x51FD;数：  
给一个二元函数提供输入，等价于先提供第一个坐标，再提供第二个坐标。

```lean
example : (Nat → Nat → Nat) = (Nat → (Nat → Nat)) := rfl
def h : Nat → (Nat → Nat) := fun m ↦ (fun n ↦ m * n)
def h' : Nat → Nat → Nat := fun m n ↦ m * n
#check h
#check h 3
#check h 3 4
#eval h 3 4
```

注意，`Nat → Nat → Nat → Nat → Nat` 表示 `Nat → (Nat → (Nat → (Nat → Nat)))`！  
另一方面，`fun m ↦ (fun n ↦ m * n)` 可以简写为 `fun m n ↦ m * n`。

```lean
-- 现在你知道如何在 Lean 里定义二元函数了。多元的情形类似：
def h'' : Nat → Nat → Nat → Nat → Nat := fun x1 x2 x3 x4 ↦ (x1 + x2) * x3 - x4
#eval h'' 4 3 2 1   -- (4 + 3) * 2 - 1 = 13
```

### 1.3.3 依赖函数

```lean
#check 6 > 5
#check 0 > 5

variable (p1 : 6 > 5) (p2 : 0 > 5)

theorem p : 6 > 5 := by exact Nat.lt_add_one 5
theorem q : 0 > 5 := sorry
```

`6 > 5` 和 `0 > 5` 都是命题（`Prop` 里的类型）。  
`#check` 只验证这个表达式是一个良构的类型。  
它**不**检查命题是否为真。

回顾 Curry–Howard 对应：  
命题 ↔ 类型  
命题的证明 ↔ 该类型的项

- `6 > 5`：这个类型有居民。  
  我们可以构造该类型的一个项（一个证明），所以该陈述为真。
- `0 > 5`：这个类型无居民。  
  不存在具有该类型的证明／项。  
  我们可以写 `variable (p2 : 0 > 5)` 来*假设*存在这样一个证明，  
  但实际上无法造出一个。  
  这会导致一个 `False` 项，而 `False` 蕴含一切。这很危险。

尽管如此，对每个 `n : Nat`，都有一个类型 `n > 5`，  
而对不同的 `n`，这些类型 `n > 5` 是不同的。

现在考虑一个新例子：对每个 `n : Nat`，考虑断言 `n ≥ 0`。  
它对任意 `n : Nat` 都平凡地为真。  
所以对任意 `n : Nat`，我们都有一个类型为 `n ≥ 0` 的项。  
这意味着我们有一个从类型 `Nat` 出发的「函数」，  
其目标 `~~~`（`n ≥ 0`）依赖于这个函数的实际输入值（`n`）。

```lean
theorem fn : (n : Nat) → (n ≥ 0) := fun n ↦ Nat.zero_le n
theorem fn' : (n : Nat) → (n < 0) := sorry
```

像这样的函数称为*依赖函数*，  
也就是说，它「映射到」的类型与其输入的值相关。

再看另一个例子。  
从数学上说，`n` 维向量是 `n` 个元素的有序组 `(x₁,x₂,⋯,xₙ)`，  
其中每个元素都是实数。  
我们也可以把一个 `n` 维向量看作函数 `f: {0, 1, ⋯, n-1} → ℝ`。  
在 Lean 里如何实现？  
对任意 `n : Nat`，Lean 提供类型 `Fin n`，表示 `{0, 1, ⋯, n-1}`。  
因此，`ℝ` 上的 `5` 维向量具有类型：

```lean
#check Fin 5 → ℝ
```

如果想对任意 `n : Nat` 定义 `ℝ` 上的 `n` 维向量，  
我们得到下面的类型，它是一个*依赖函数类型*：

```lean
#check (n : Nat) → (Fin n → ℝ)
variable (vec : (n : Nat) → (Fin n → ℝ)) -- vec 把 n 映到 ℝ 上 n 维向量的类型
#check vec 5 -- ℝ 上 5 维向量的类型
```

### 1.3.4 相关 Tactic

1. `intro`  
   要定义 `f : ℕ → ℝ, n ↦ sin n`，我们引入一个任意的 `n : ℕ` 并给出公式。

```lean
def g' : Nat → Nat := fun n => n * 2

-- tactic 版本：`intro` 引入输入
def g_tac : Nat → Nat := by
  -- 目标：造一个函数 ℕ → ℕ
  intro n
  -- 现在目标：给出一个 Nat 值
  exact n * 2

-- 多个参数：`Nat → Nat → Nat` 表示 `Nat → (Nat → Nat)`
def gmul : Nat → Nat → Nat := by
  intro m
  intro n
  exact m * n

-- 一次可以引入多个变量
def gmul' : Nat → Nat → Nat → Nat := by
  intro m n l
  exact m * n + l

-- 依赖函数的做法相同
def fn'' : (n : Nat) → (n ≥ 0) := by
  intro m
  -- 目标：证明 m ≥ 0
  exact Nat.zero_le m
```

1. `funext`（函数外延性）  
   两个函数相等，当且仅当它们在所有输入上一致：`∀ x, f x = g x`

```lean
example : (fun (n : Nat) ↦ 2 * n) = (fun (n : Nat) ↦ n + n) := by
  funext x
  exact Nat.two_mul x
-- `fun n ↦ ...` 是匿名函数 / lambda 函数。
```

1. `apply_fun`  
   给定 `h : x = y` 和 `f`，我们得到 `f x = f y`

```lean
example (x y : Nat) (h : x = y) : x * x = y * y := by
  apply_fun (fun n ↦ n * n) at h
  exact h

-- 另一种证明练习
example (x y : Nat) (h : x = y) : x * x = y * y := by
  sorry

-- 在目标上使用 `apply_fun`：它要求 f 是单射
example (x y : Nat) (f : Nat → Nat) (h : f x = f y) : x = y := by
  apply_fun f
  · exact h
  · sorry -- 需要 f 的单射性
```
