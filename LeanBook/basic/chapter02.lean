/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 2 章　プログラミング言語としての Lean
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 2.1　式と型

-- ### すべての式に型がある

set_option linter.missingDocs false

namespace Chapter02

/-- info: 3 : Nat -/
#guard_msgs in
#check 3
/-- info: 3 + 4 : Nat -/
#guard_msgs in
#check 3 + 4
/-- info: "Lean" : String -/
#guard_msgs in
#check "Lean"
/-- info: [1, 2, 3] : List Nat -/
#guard_msgs in
#check [1, 2, 3]

/-- info: 3 : Int -/
#guard_msgs in
#check (3 : Int)

/-- info: 7 -/
#guard_msgs in
#eval 3 + 4
/-- info: -2 -/
#guard_msgs in
#eval (3 : Int) - 5

-- ### 名前を付ける

def three : Nat := 3

/-- info: Chapter02.three : Nat -/
#guard_msgs in
#check three
/-- info: 7 -/
#guard_msgs in
#eval three + 4

-- ## 2.2　関数

-- ### 関数を作る・使う

/-- info: fun n ↦ n + 1 : Nat → Nat -/
#guard_msgs in
#check fun n : Nat => n + 1

/-- info: 6 -/
#guard_msgs in
#eval (fun n : Nat => n + 1) 5

def addTwo' : Nat → Nat :=
  fun n => n + 2

def addTwo (n : Nat) : Nat :=
  n + 2

/-- info: 5 -/
#guard_msgs in
#eval addTwo 3

-- ### 引数が 2 つ以上の関数

def add (m n : Nat) : Nat :=
  m + n

/-- info: Chapter02.add (m n : Nat) : Nat -/
#guard_msgs in
#check add
/-- info: add 2 : Nat → Nat -/
#guard_msgs in
#check add 2
/-- info: 7 -/
#guard_msgs in
#eval add 2 5

def applyTwice (f : Nat → Nat) (n : Nat) : Nat :=
  f (f n)

/-- info: 14 -/
#guard_msgs in
#eval applyTwice addTwo 10
/-- info: 81 -/
#guard_msgs in
#eval applyTwice (fun n => n * n) 3

-- ### 局所的な名前

def sumOfSquares (x y : Nat) : Nat :=
  let a := x * x
  let b := y * y
  a + b

/-- info: 25 -/
#guard_msgs in
#eval sumOfSquares 3 4

-- ## 2.3　型の階層

/-- info: Nat : Type -/
#guard_msgs in
#check Nat
/-- info: Nat → Nat : Type -/
#guard_msgs in
#check Nat → Nat
/-- info: Type : Type 1 -/
#guard_msgs in
#check Type

/-- info: 2 + 2 = 4 : Prop -/
#guard_msgs in
#check 2 + 2 = 4
/-- info: Prop : Type -/
#guard_msgs in
#check Prop

theorem two_add_two : 2 + 2 = 4 :=
  rfl

/-- info: Chapter02.two_add_two : 2 + 2 = 4 -/
#guard_msgs in
#check two_add_two

-- ## 2.4　依存関数型と引数の種類

-- ### 依存関数型

def zeroVector (n : Nat) : Vector Nat n :=
  Vector.replicate n 0

/-- info: Chapter02.zeroVector (n : Nat) : Vector Nat n -/
#guard_msgs in
#check zeroVector
/-- info: #v[0, 0, 0, 0] -/
#guard_msgs in
#eval zeroVector 4

example : (∀ n : Nat, n + 0 = n) = ((n : Nat) → n + 0 = n) :=
  rfl

-- ### 引数を囲む括弧

def explicitId (α : Type) (x : α) : α :=
  x

def implicitId {α : Type} (x : α) : α :=
  x

/-- info: 3 -/
#guard_msgs in
#eval explicitId Nat 3
/-- info: 3 -/
#guard_msgs in
#eval implicitId 3

/-- info: 3 -/
#guard_msgs in
#eval implicitId (α := Int) 3
/-- info: @implicitId : {α : Type} → α → α -/
#guard_msgs in
#check @implicitId

-- ## 2.5　データを定義する

-- ### 帰納型

inductive Sign where
  | negative
  | zero
  | positive

/-- info: Chapter02.Sign.positive : Sign -/
#guard_msgs in
#check Sign.positive

-- ### 場合分けと再帰

def Sign.negate (s : Sign) : Sign :=
  match s with
  | Sign.negative => Sign.positive
  | Sign.zero => Sign.zero
  | Sign.positive => Sign.negative

def double (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => double n + 2

/-- info: 10 -/
#guard_msgs in
#eval double 5

def length {α : Type} (xs : List α) : Nat :=
  match xs with
  | [] => 0
  | _ :: tail => length tail + 1

/-- info: 3 -/
#guard_msgs in
#eval length [10, 20, 30]

-- ### 構造体

structure Point where
  x : Int
  y : Int

def origin : Point :=
  { x := 0, y := 0 }

def p₁ : Point :=
  ⟨3, 4⟩

/-- info: 3 -/
#guard_msgs in
#eval p₁.x
/-- info: 4 -/
#guard_msgs in
#eval p₁.y

def Point.add (p q : Point) : Point :=
  { x := p.x + q.x, y := p.y + q.y }

/-- info: 6 -/
#guard_msgs in
#eval (p₁.add p₁).x

def pair : Nat × String :=
  (3, "three")

/-- info: 3 -/
#guard_msgs in
#eval pair.1
/-- info: "three" -/
#guard_msgs in
#eval pair.2

-- ## 2.6　型クラス

-- ### 記号の意味を型ごとに決める

instance : Add Point where
  add p q := Point.add p q

/-- info: 6 -/
#guard_msgs in
#eval (p₁ + p₁).x

-- ### 型クラスを仮定する

def addThree {α : Type} [Add α] (a b c : α) : α :=
  a + b + c

/-- info: 6 -/
#guard_msgs in
#eval addThree 1 2 3
/-- info: 12 -/
#guard_msgs in
#eval (addThree p₁ p₁ p₁).y

-- ### 順序と判定可能性

/-- info: 3 ≤ 5 : Prop -/
#guard_msgs in
#check 3 ≤ 5

def minWithTen (n : Nat) : Nat :=
  if n < 10 then n else 10

/-- info: 3 -/
#guard_msgs in
#eval minWithTen 3
/-- info: 10 -/
#guard_msgs in
#eval minWithTen 20

-- ## 2.7　命題を定義する

-- ### 述語

def IsEven (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k

/-- info: Chapter02.IsEven (n : Nat) : Prop -/
#guard_msgs in
#check IsEven
/-- info: IsEven 6 : Prop -/
#guard_msgs in
#check IsEven 6

-- ### `Prop` と `Bool`

def isEvenB (n : Nat) : Bool :=
  n % 2 == 0

/-- info: true -/
#guard_msgs in
#eval isEvenB 6
/-- info: false -/
#guard_msgs in
#eval isEvenB 7

-- ## 2.8　定理の主張を書く

-- ### `theorem`

theorem isEven_six : IsEven 6 :=
  ⟨3, rfl⟩

-- ### 仮定のある定理

theorem isEven_double (n : Nat) : IsEven (2 * n) :=
  ⟨n, rfl⟩

theorem isEven_add {m n : Nat} (hm : IsEven m) (hn : IsEven n) : IsEven (m + n) :=
  match hm, hn with
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by omega⟩

-- ### 定理を使う

/-- info: isEven_double 7 : IsEven (2 * 7) -/
#guard_msgs in
#check isEven_double 7
/-- info: isEven_add isEven_six (isEven_double 7) : IsEven (6 + 2 * 7) -/
#guard_msgs in
#check isEven_add isEven_six (isEven_double 7)

example : ∀ {m n : Nat}, IsEven m → IsEven n → IsEven (m + n) :=
  @isEven_add

-- ## 2.9　論理記号の正体

-- ### 等号

/-- info: And (a b : Prop) : Prop -/
#guard_msgs in
#check And
/-- info: @And.intro : ∀ {a b : Prop}, a → b → a ∧ b -/
#guard_msgs in
#check @And.intro
/-- info: @Or.inl : ∀ {a b : Prop}, a → a ∨ b -/
#guard_msgs in
#check @Or.inl
/-- info: @Exists.intro : ∀ {α : Sort u_1} {p : α → Prop} (w : α), p w → Exists p -/
#guard_msgs in
#check @Exists.intro
/-- info: @Eq.refl : ∀ {α : Sort u_1} (a : α), a = a -/
#guard_msgs in
#check @Eq.refl

-- ## 2.10　証明項を書く

-- ### 証明項の部品

theorem isEven_add_two {m : Nat} (hm : IsEven m) : IsEven (m + 2) :=
  isEven_add hm (isEven_double 1)

-- ### 途中の結果に名前を付ける

example {m : Nat} (hm : IsEven m) : IsEven (m + 2 + 2) :=
  have h₁ : IsEven (m + 2) := isEven_add_two hm
  have h₂ : IsEven (m + 2 + 2) := isEven_add_two h₁
  h₂

-- ### 証明を後回しにする

theorem isEven_mul {m : Nat} (n : Nat) (hm : IsEven m) : IsEven (m * n) :=
  sorry

-- ### 計算で成り立つ等式

example : 2 + 2 = 4 :=
  rfl

example : double 3 = 6 :=
  rfl

example (n : Nat) : n + 0 = n :=
  rfl

example (n : Nat) : 0 + n = n :=
  Nat.zero_add n

-- ## 2.11　ファイルを整理する

-- ### 名前空間

namespace Geometry

def unitX : Point :=
  { x := 1, y := 0 }

end Geometry

/-- info: 1 -/
#guard_msgs in
#eval Geometry.unitX.x

open Geometry in
/-- info: 1 -/
#guard_msgs in
#eval unitX.x

-- ### 変数の宣言

section

variable {m n : Nat}

theorem isEven_add_self (hm : IsEven m) : IsEven (m + m) :=
  isEven_add hm hm

theorem isEven_add_comm (h : IsEven (m + n)) : IsEven (n + m) :=
  Nat.add_comm m n ▸ h

end

-- ### 記法と略称

abbrev NatPair := Nat × Nat

def swap (p : NatPair) : NatPair :=
  (p.2, p.1)

/-- info: (2, 1) -/
#guard_msgs in
#eval swap (1, 2)

-- ## 演習問題

def square (n : Nat) : Nat :=
  sorry

example : square 5 = 25 :=
  sorry

def sum (xs : List Nat) : Nat :=
  sorry

example : sum [1, 2, 3, 4] = 10 :=
  sorry

structure Vec3 where
  x : Int
  y : Int
  z : Int

instance : Add Vec3 where
  add u v := sorry

def IsOdd (n : Nat) : Prop :=
  sorry

example : IsOdd 7 :=
  sorry

example {m : Nat} (hm : IsEven m) (n : Nat) : IsEven (m + 2 * n) :=
  sorry

example (P Q R : Prop) (hP : P) (hQ : Q) : And (Or P R) Q :=
  sorry

example (n : Nat) : n * 0 = 0 :=
  sorry

example (n : Nat) : 0 * n = 0 :=
  sorry

end Chapter02
