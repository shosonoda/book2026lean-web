/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 6 章　Lean の仕組み
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 6.1　全体像

import Mathlib
set_option linter.missingDocs false

namespace Chapter06

open Lean

/-- info: Lean.Syntax : Type -/
#guard_msgs in
#check Lean.Syntax
/-- info: Lean.Expr : Type -/
#guard_msgs in
#check Lean.Expr
/-- info: Lean.Environment : Type -/
#guard_msgs in
#check Lean.Environment

-- ## 6.2　構文解析と記法の拡張

-- ### 構文木

/-- info: («term_+_» `x "+" `y) -/
#guard_msgs in
#eval show CoreM Unit from do
  let result := Lean.Parser.runParserCategory (← getEnv) `term "x + y"
  match result with
  | .ok stx => IO.println stx
  | .error e => IO.println e

-- ### 記法を追加する

/-- 2 つの実数の差の 2 乗． -/
def sqDist (a b : ℝ) : ℝ :=
  (a - b) ^ 2

infix:70 " ⊹ " => sqDist

example : (1 : ℝ) ⊹ 3 = 4 := by
  unfold sqDist
  norm_num

syntax "myTrue" : term

macro_rules
  | `(myTrue) => `(True)

/-- info: True : Prop -/
#guard_msgs in
#check myTrue

-- ## 6.3　エラボレーション

-- ### 省略された情報を補う

/-- info: fun n ↦ n + 1 : ℕ → ℕ -/
#guard_msgs in
#check fun n : Nat => n + 1

set_option pp.all true in
/-- info: fun (n : Nat) ↦
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) n
    (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) : (n : Nat) → Nat -/
#guard_msgs in
#check fun n : Nat => n + 1

/-- info: fun n ↦ ↑n + 1 : ℕ → ℝ -/
#guard_msgs in
#check fun n : ℕ => (n : ℝ) + 1

-- ## 6.4　カーネルと型理論

-- ### カーネルが検査するもの

theorem and_swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  constructor
  · exact h.right
  · exact h.left

/-- info: theorem Chapter06.and_swap : ∀ (P Q : Prop), P ∧ Q → Q ∧ P :=
fun P Q h ↦ ⟨h.right, h.left⟩ -/
#guard_msgs in
#print and_swap

-- ### 定義による等しさ

/-- 自然数を 2 倍する． -/
def double (n : ℕ) : ℕ :=
  n + n

example : (fun x : ℕ => x + 1) 2 = 3 :=
  rfl

example : double 3 = 6 :=
  rfl

example (P : Prop) (h₁ h₂ : P) : h₁ = h₂ :=
  rfl

-- ### 帰納型と再帰子

/-- info: @Nat.rec : {motive : ℕ → Sort u_1} → motive Nat.zero → ((n : ℕ) → motive n → motive n.succ) → (t : ℕ) → motive t -/
#guard_msgs in
#check @Nat.rec

-- ## 6.5　公理

-- ### Lean の 3 つの公理

/-- info: @propext : ∀ {a b : Prop}, (a ↔ b) → a = b -/
#guard_msgs in
#check @propext
/-- info: @Quot.sound : ∀ {α : Sort u_1} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b -/
#guard_msgs in
#check @Quot.sound
/-- info: @Classical.choice : {α : Sort u_1} → Nonempty α → α -/
#guard_msgs in
#check @Classical.choice

example (P Q : Prop) (h : P ↔ Q) : P = Q :=
  propext h

/-- 2 で割った余りが等しい． -/
def SameParity (a b : ℕ) : Prop :=
  a % 2 = b % 2

example : Quot.mk SameParity 0 = Quot.mk SameParity 2 :=
  Quot.sound rfl

/-- info: Classical.em (p : Prop) : p ∨ ¬p -/
#guard_msgs in
#check Classical.em

/-- 存在が保証された自然数を 1 つ選ぶ． -/
noncomputable def chosen (h : ∃ n : ℕ, 10 < n) : ℕ :=
  Classical.choose h

example (h : ∃ n : ℕ, 10 < n) : 10 < chosen h :=
  Classical.choose_spec h

-- ### 定理が依存する公理を調べる

/-- info: 'Chapter06.and_swap' does not depend on any axioms -/
#guard_msgs in
#print axioms and_swap

theorem sq_nonneg' (x : ℝ) : 0 ≤ x ^ 2 :=
  sq_nonneg x

/-- info: 'Chapter06.sq_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sq_nonneg'

theorem unfinished (P : Prop) : P :=
  sorry

/-- info: 'Chapter06.unfinished' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms unfinished

set_option linter.style.native false in
theorem proofByNative : 10 < 20 := by
  native_decide

/-- info: 'Chapter06.proofByNative' depends on axioms: [proofByNative._native.native_decide.ax_1_1] -/
#guard_msgs in
#print axioms proofByNative

-- ## 演習問題

/-- info: fun n x ↦ ↑n * x : ℕ → ℝ → ℝ -/
#guard_msgs in
#check fun (n : ℕ) (x : ℝ) => n * x

example (n : ℕ) : double n = n + n :=
  sorry

example (n : ℕ) : double n = 2 * n :=
  sorry

theorem ex₁ (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q :=
  ⟨hP, hQ⟩

theorem ex₂ (P : Prop) : ¬ ¬ P → P := by
  intro h
  by_contra hn
  exact h hn

theorem ex₃ (x : ℝ) : x + 0 = x := by
  simp

theorem suspicious (x : ℝ) (h₁ : x < 0) (h₂ : 0 < x) : x = 42 := by
  linarith

end Chapter06
