/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 10 章　集合と位相
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 10.1　対応表

import Mathlib
set_option linter.missingDocs false

namespace Chapter10

open Filter Topology

-- ## 10.2　集合と写像：Cantor の定理

-- ### 主張

/-- info: @Function.cantor_surjective : ∀ {α : Type u_1} (f : α → Set α), ¬Function.Surjective f -/
#guard_msgs in
#check @Function.cantor_surjective

-- ### 対角線論法

theorem cantor {α : Type*} (f : α → Set α) : ¬ Function.Surjective f := by
  intro hf
  let D : Set α := {x | x ∉ f x}
  obtain ⟨a, ha⟩ := hf D
  have h : a ∈ D ↔ a ∉ f a := Iff.rfl
  rw [ha] at h
  exact iff_not_self h

-- ## 10.3　極限をフィルターで書く

-- ### フィルターの定義

/-- info: @mem_atTop_sets : ∀ {α : Type u_1} [inst : Preorder α] [IsDirectedOrder α] [Nonempty α] {s : Set α},
  s ∈ atTop ↔ ∃ a, ∀ (b : α), a ≤ b → b ∈ s -/
#guard_msgs in
#check @mem_atTop_sets

/-- info: @Metric.mem_nhds_iff : ∀ {α : Type u_1} [inst : PseudoMetricSpace α] {x : α} {s : Set α},
  s ∈ 𝓝 x ↔ ∃ ε > 0, Metric.ball x ε ⊆ s -/
#guard_msgs in
#check @Metric.mem_nhds_iff

-- ### 極限の定義

/-- info: @tendsto_def : ∀ {α : Type u_1} {β : Type u_2} {f : α → β} {l₁ : Filter α} {l₂ : Filter β},
  Tendsto f l₁ l₂ ↔ ∀ s ∈ l₂, f ⁻¹' s ∈ l₁ -/
#guard_msgs in
#check @tendsto_def

-- ### 「十分大きい $n$ について」

/-- info: @eventually_atTop : ∀ {α : Type u_1} [inst : Preorder α] [IsDirectedOrder α] {p : α → Prop} [Nonempty α],
  (∀ᶠ (x : α) in atTop, p x) ↔ ∃ a, ∀ (b : α), a ≤ b → p b -/
#guard_msgs in
#check @eventually_atTop

example (s : ℕ → ℝ) (a : ℝ) (h : Tendsto s atTop (𝓝 a)) :
    ∀ᶠ n in atTop, |s n - a| < 1 := by
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h 1 one_pos
  rw [eventually_atTop]
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩

-- ### 極限の一意性

/-- info: @tendsto_nhds_unique : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [T2Space X] {f : Y → X}
  {l : Filter Y} {a b : X} [l.NeBot], Tendsto f l (𝓝 a) → Tendsto f l (𝓝 b) → a = b -/
#guard_msgs in
#check @tendsto_nhds_unique

example (s : ℕ → ℝ) (a b : ℝ)
    (ha : Tendsto s atTop (𝓝 a)) (hb : Tendsto s atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

-- ## 10.4　連続性

-- ### 位相空間の定義

example : IsOpen (Set.Ioo (0 : ℝ) 1) :=
  isOpen_Ioo

example : IsClosed (Set.Icc (0 : ℝ) 1) :=
  isClosed_Icc

example {X : Type*} [TopologicalSpace X] (s t : Set X) (hs : IsOpen s) (ht : IsOpen t) :
    IsOpen (s ∩ t) :=
  hs.inter ht

-- ### 連続性の 2 つの定義

/-- info: @continuous_def : ∀ {X : Type u_1} {Y : Type u_2} {x : TopologicalSpace X} {x_1 : TopologicalSpace Y} {f : X → Y},
  Continuous f ↔ ∀ (s : Set Y), IsOpen s → IsOpen (f ⁻¹' s) -/
#guard_msgs in
#check @continuous_def
/-- info: @Metric.continuous_iff : ∀ {α : Type u_1} {β : Type u_2} [inst : PseudoMetricSpace α] [inst_1 : PseudoMetricSpace β]
  {f : α → β}, Continuous f ↔ ∀ (b : α), ∀ ε > 0, ∃ δ > 0, ∀ (a : α), dist a b < δ → dist (f a) (f b) < ε -/
#guard_msgs in
#check @Metric.continuous_iff

-- ### 開集合の逆像で証明する

example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous (g ∘ f) := by
  rw [continuous_def] at *
  intro s hs
  exact hf _ (hg s hs)

-- ### $\varepsilon$-$\delta$ 論法で証明する

example : Continuous (fun x : ℝ => 2 * x + 1) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro a ha
  rw [Real.dist_eq] at *
  have h : 2 * a + 1 - (2 * b + 1) = 2 * (a - b) := by ring
  rw [h, abs_mul, abs_two]
  linarith

example : Continuous (fun x : ℝ => 2 * x + 1) := by
  fun_prop

-- ### 連続性から開集合と閉集合を作る

example (f : ℝ → ℝ) (hf : Continuous f) : IsOpen {x | 0 < f x} :=
  isOpen_lt continuous_const hf

example (f : ℝ → ℝ) (hf : Continuous f) : IsClosed {x | f x = 0} :=
  isClosed_eq hf continuous_const

-- ## 10.5　コンパクト性

-- ### 定義

/-- info: @isCompact_iff_finite_subcover : ∀ {X : Type u_1} [inst : TopologicalSpace X] {s : Set X},
  IsCompact s ↔ ∀ {ι : Type u_1} (U : ι → Set X), (∀ (i : ι), IsOpen (U i)) → s ⊆ ⋃ i, U i → ∃ t, s ⊆ ⋃ i ∈ t, U i -/
#guard_msgs in
#check @isCompact_iff_finite_subcover

-- ### 基本的な定理

example : IsCompact (Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc

/-- info: @IsCompact.image : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y] {s : Set X}
  {f : X → Y}, IsCompact s → Continuous f → IsCompact (f '' s) -/
#guard_msgs in
#check @IsCompact.image

example (f : ℝ → ℝ) (hf : Continuous f) : IsCompact (f '' Set.Icc 0 1) :=
  isCompact_Icc.image hf

/-- info: @IsClosed.isCompact : ∀ {X : Type u_1} [inst : TopologicalSpace X] {s : Set X} [CompactSpace X],
  IsClosed s → IsCompact s -/
#guard_msgs in
#check @IsClosed.isCompact
/-- info: @IsCompact.isClosed : ∀ {X : Type u_1} [inst : TopologicalSpace X] [T2Space X] {s : Set X}, IsCompact s → IsClosed s -/
#guard_msgs in
#check @IsCompact.isClosed

/-- info: @Metric.isCompact_iff_isClosed_bounded : ∀ {α : Type u_1} {s : Set α} [inst : MetricSpace α] [ProperSpace α],
  IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s -/
#guard_msgs in
#check @Metric.isCompact_iff_isClosed_bounded

-- ## 10.6　例題：コンパクト空間から Hausdorff 空間への連続な全単射

-- ### 補題を探す

/-- info: @continuous_iff_isClosed : ∀ {X : Type u_1} {Y : Type u_2} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  {f : X → Y}, Continuous f ↔ ∀ (s : Set Y), IsClosed s → IsClosed (f ⁻¹' s) -/
#guard_msgs in
#check @continuous_iff_isClosed

/-- info: @Equiv.image_eq_preimage_symm : ∀ {α : Type u_1} {β : Type u_2} (e : α ≃ β) (s : Set α), ⇑e '' s = ⇑e.symm ⁻¹' s -/
#guard_msgs in
#check @Equiv.image_eq_preimage_symm

-- ### 証明を書く

theorem continuous_symm_of_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : X ≃ Y) (hf : Continuous f) : Continuous f.symm := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hC' : IsCompact C := hC.isCompact
  have himg : IsCompact (f '' C) := hC'.image hf
  have heq : f.symm ⁻¹' C = f '' C := (Equiv.image_eq_preimage_symm f C).symm
  rw [heq]
  exact himg.isClosed

-- ### Mathlib の定理

/-- info: @Continuous.homeoOfEquivCompactToT2 : {X : Type u_1} →
  {Y : Type u_2} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] → [CompactSpace X] → [T2Space Y] → {f : X ≃ Y} → Continuous ⇑f → X ≃ₜ Y -/
#guard_msgs in
#check @Continuous.homeoOfEquivCompactToT2

-- ## 演習問題

example {α β γ : Type*} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  sorry

example (f : ℕ → (ℕ → ℕ)) : ¬ Function.Surjective f := by
  sorry

example (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := by
  sorry

example : Continuous (fun x : ℝ => 3 * x - 2) := by
  rw [Metric.continuous_iff]
  sorry

example {X : Type*} [TopologicalSpace X] (s t : Set X) (hs : IsClosed s) (ht : IsClosed t) :
    IsClosed (s ∪ t) := by
  sorry

example (f : ℝ → ℝ) (hf : Continuous f) : Bornology.IsBounded (f '' Set.Icc 0 1) := by
  sorry

end Chapter10
