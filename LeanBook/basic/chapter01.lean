/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 1 章　基本構文
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 1.1　規則の読み方

-- ### Lean の `example` の読み方

set_option linter.missingDocs false

namespace Chapter01

example (P Q : Prop) (hPQ : P → Q) (hP : P) : Q :=
  hPQ hP

example (P Q : Prop) (hPQ : P → Q) (hP : P) : Q := by
  apply hPQ
  exact hP

-- ## 1.2　含意

-- ### 仮定規則

example (P : Prop) (h : P) : P :=
  h

example (P : Prop) (h : P) : P := by
  exact h

-- ### 含意の導入

example (P : Prop) : P → P :=
  fun h => h

example (P : Prop) : P → P := by
  intro h
  exact h

example (P Q : Prop) : P → Q → P :=
  fun hP => fun _ => hP

example (P Q : Prop) : P → Q → P := by
  intro hP _
  exact hP

-- ### 含意の除去

example (P Q : Prop) (hPQ : P → Q) (hP : P) : Q :=
  hPQ hP

example (P Q : Prop) (hPQ : P → Q) (hP : P) : Q := by
  apply hPQ
  exact hP

-- ## 1.3　連言

-- ### 連言の導入

example (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q :=
  ⟨hP, hQ⟩

example (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := by
  constructor
  · exact hP
  · exact hQ

-- ### 連言の除去

example (P Q : Prop) (h : P ∧ Q) : P :=
  h.left

example (P Q : Prop) (h : P ∧ Q) : Q :=
  h.right

example (P Q : Prop) (h : P ∧ Q) : Q := by
  obtain ⟨_, hQ⟩ := h
  exact hQ

-- ## 1.4　選言

-- ### 選言の導入

example (P Q : Prop) (hP : P) : P ∨ Q :=
  Or.inl hP

example (P Q : Prop) (hQ : Q) : P ∨ Q :=
  Or.inr hQ

example (P Q : Prop) (hP : P) : P ∨ Q := by
  left
  exact hP

-- ### 選言の除去

example (P Q R : Prop) (h : P ∨ Q) (hPR : P → R) (hQR : Q → R) : R :=
  match h with
  | Or.inl hP => hPR hP
  | Or.inr hQ => hQR hQ

example (P Q R : Prop) (h : P ∨ Q) (hPR : P → R) (hQR : Q → R) : R := by
  rcases h with hP | hQ
  · exact hPR hP
  · exact hQR hQ

-- ## 1.5　真・偽・否定

-- ### 真の導入

example : True :=
  True.intro

example : True := by
  trivial

-- ### 偽の除去

example (P : Prop) (h : False) : P :=
  False.elim h

example (P : Prop) (h : False) : P := by
  exfalso
  exact h

-- ### 否定

example (P Q : Prop) (hPQ : P → Q) (hNQ : ¬ Q) : ¬ P :=
  fun hP => hNQ (hPQ hP)

example (P Q : Prop) (hPQ : P → Q) (hNQ : ¬ Q) : ¬ P := by
  intro hP
  apply hNQ
  apply hPQ
  exact hP

example (P : Prop) (hP : P) (hNP : ¬ P) : False :=
  hNP hP

example (P Q : Prop) (hP : P) (hNP : ¬ P) : Q :=
  absurd hP hNP

example (P Q : Prop) (hP : P) (hNP : ¬ P) : Q := by
  contradiction

-- ## 1.6　同値

example (P Q : Prop) (hPQ : P → Q) (hQP : Q → P) : P ↔ Q :=
  ⟨hPQ, hQP⟩

example (P Q : Prop) (h : P ↔ Q) (hP : P) : Q :=
  h.mp hP

example (P Q : Prop) (h : P ↔ Q) (hQ : Q) : P :=
  h.mpr hQ

example (P Q : Prop) : P ∧ Q ↔ Q ∧ P := by
  constructor
  · intro h
    exact ⟨h.right, h.left⟩
  · intro h
    exact ⟨h.right, h.left⟩

-- ## 1.7　全称

-- ### 全称の導入

example (α : Type) (P Q : α → Prop)
    (hPQ : ∀ x : α, P x → Q x) (hP : ∀ x : α, P x) : ∀ x : α, Q x :=
  fun x => hPQ x (hP x)

example (α : Type) (P Q : α → Prop)
    (hPQ : ∀ x : α, P x → Q x) (hP : ∀ x : α, P x) : ∀ x : α, Q x := by
  intro x
  apply hPQ x
  exact hP x

-- ### 全称の除去

example (α : Type) (P : α → Prop) (a : α) (h : ∀ x : α, P x) : P a :=
  h a

example (α : Type) (P : α → Prop) (a : α) (h : ∀ x : α, P x) : P a := by
  specialize h a
  exact h

-- ## 1.8　存在

-- ### 存在の導入

example (α : Type) (P : α → Prop) (a : α) (ha : P a) : ∃ x : α, P x :=
  ⟨a, ha⟩

example : ∃ k : Nat, 6 = 2 * k :=
  ⟨3, rfl⟩

example : ∃ k : Nat, 6 = 2 * k := by
  exists 3

-- ### 存在の除去

example (α : Type) (P Q : α → Prop)
    (h : ∃ x : α, P x) (hPQ : ∀ x : α, P x → Q x) : ∃ x : α, Q x :=
  let ⟨y, hy⟩ := h
  ⟨y, hPQ y hy⟩

example (α : Type) (P Q : α → Prop)
    (h : ∃ x : α, P x) (hPQ : ∀ x : α, P x → Q x) : ∃ x : α, Q x := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, hPQ y hy⟩

-- ## 1.9　等号

-- ### 等号の導入

example (α : Type) (a : α) : a = a :=
  rfl

example : 2 + 3 = 5 :=
  rfl

example : 2 + 3 = 5 := by
  rfl

-- ### 等号の除去

example (α : Type) (P : α → Prop) (a b : α) (e : a = b) (ha : P a) : P b :=
  e ▸ ha

example (α : Type) (P : α → Prop) (a b : α) (e : a = b) (ha : P a) : P b := by
  subst e
  exact ha

example (α : Type) (a b : α) (e : a = b) : b = a :=
  e ▸ rfl

example (α : Type) (a b c : α) (e₁ : a = b) (e₂ : b = c) : a = c :=
  Eq.trans e₁ e₂

example (α β : Type) (f : α → β) (a b : α) (e : a = b) : f a = f b :=
  congrArg f e

-- ## 1.10　古典論理

example (P : Prop) : P ∨ ¬ P :=
  Classical.em P

example (P : Prop) (h : ¬ P → False) : P :=
  Classical.byContradiction h

example (P : Prop) (h : ¬ P → False) : P :=
  match Classical.em P with
  | Or.inl hP => hP
  | Or.inr hNP => False.elim (h hNP)

example (P : Prop) (h : ¬ ¬ P) : P := by
  by_cases hP : P
  · exact hP
  · exfalso
    exact h hP

-- ## 1.11　規則を組み合わせる

-- ### 全称と連言

example (α : Type) (P Q : α → Prop) (h : ∀ z : α, P z ∧ Q z) :
    (∀ x : α, P x) ∧ (∀ y : α, Q y) :=
  ⟨fun x => (h x).left, fun y => (h y).right⟩

example (α : Type) (P Q : α → Prop) (h : ∀ z : α, P z ∧ Q z) :
    (∀ x : α, P x) ∧ (∀ y : α, Q y) := by
  constructor
  · intro x
    exact (h x).left
  · intro y
    exact (h y).right

-- ### 否定と選言

example (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ P ∧ ¬ Q :=
  ⟨fun hP => h (Or.inl hP), fun hQ => h (Or.inr hQ)⟩

example (P Q : Prop) (h : ¬ (P ∨ Q)) : ¬ P ∧ ¬ Q := by
  constructor
  · intro hP
    apply h
    left
    exact hP
  · intro hQ
    apply h
    right
    exact hQ

-- ### 存在と選言

example (α : Type) (P Q R : α → Prop)
    (h : ∃ x : α, P x) (hPQR : ∀ x : α, P x → Q x ∨ R x) :
    (∃ x : α, Q x) ∨ (∃ x : α, R x) :=
  let ⟨y, hy⟩ := h
  match hPQR y hy with
  | Or.inl hQ => Or.inl ⟨y, hQ⟩
  | Or.inr hR => Or.inr ⟨y, hR⟩

example (α : Type) (P Q R : α → Prop)
    (h : ∃ x : α, P x) (hPQR : ∀ x : α, P x → Q x ∨ R x) :
    (∃ x : α, Q x) ∨ (∃ x : α, R x) := by
  obtain ⟨y, hy⟩ := h
  rcases hPQR y hy with hQ | hR
  · left
    exact ⟨y, hQ⟩
  · right
    exact ⟨y, hR⟩

-- ## 演習問題

example (P Q : Prop) : P ∧ Q → Q ∧ P :=
  sorry

example (P Q : Prop) : P ∨ Q → Q ∨ P :=
  sorry

example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) : P → R :=
  sorry

example (P : Prop) (hP : P) : ¬ ¬ P :=
  sorry

example (α : Type) (P Q : α → Prop)
    (h : ∀ x : α, P x → Q x) (a : α) (ha : P a) : Q a :=
  sorry

example (α : Type) (P : α → Prop) (h : ¬ ∃ x : α, P x) : ∀ x : α, ¬ P x :=
  sorry

example (α : Type) (a b c : α) (e₁ : a = b) (e₂ : b = c) : a = c :=
  sorry

example (P : Prop) : P ∨ ¬ P :=
  Classical.byContradiction (fun h => sorry)

end Chapter01
