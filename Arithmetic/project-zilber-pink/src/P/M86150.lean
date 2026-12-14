import Mathlib
import P.M90262

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w425081

open Finset

noncomputable section

variable {n : ℕ} (τ : ℂ → Fin n → ℂ) (w421579 : Finset ℂ) (x : ℂ → Fin 8 → ℤ)

theorem w809505 {D E : ℕ} {S' : Finset (Fin n)} (β : Fin 8 → ℕ)
    (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) (a : Fin n → ℕ) (ha : ∀ k, k ∉ S' → a k = 0)
    (hE : ∀ k, a k ≤ E) : (fun u : w421579 => mono τ x β a (u : ℂ)) ∈ w133640 τ w421579 x D E S' :=
  Submodule.subset_span ⟨β, hβ, a, ha, hE, rfl⟩

theorem w346428 {D E D' E' : ℕ} {S' : Finset (Fin n)} {f : w421579 → ℂ}
    (h : f ∈ w133640 τ w421579 x D E S') (hD : D = D') (hE : E = E') : f ∈ w133640 τ w421579 x D' E' S' :=
  hD ▸ hE ▸ h

theorem w168715 (β β' : Fin 8 → ℕ) (a a' : Fin n → ℕ) (u : ℂ) :
    mono τ x β a u * mono τ x β' a' u = mono τ x (β + β') (a + a') u := by
  simp only [mono, w595827, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem w322266 {D E D' E' : ℕ} {S' : Finset (Fin n)} {f g : w421579 → ℂ}
    (hf : f ∈ w133640 τ w421579 x D E S') (hg : g ∈ w133640 τ w421579 x D' E' S') :
    f * g ∈ w133640 τ w421579 x (D + D') (E + E') S' := by
  have key : w133640 τ w421579 x D E S' * w133640 τ w421579 x D' E' S' ≤ w133640 τ w421579 x (D + D') (E + E') S' := by
    unfold w133640
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.2
    rintro _ ⟨f, ⟨β, hβ, a, ha, w931121, rfl⟩, g, ⟨β', hβ', a', ha', w320622, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨β + β', ?_, a + a', ?_, ?_, ?_⟩
    · rw [Finset.Nat.mem_antidiagonalTuple] at hβ hβ' ⊢
      simp [Finset.sum_add_distrib, hβ, hβ']
    · intro k hk
      simp [ha k hk, ha' k hk]
    · intro k
      exact Nat.add_le_add (w931121 k) (w320622 k)
    · funext u
      exact w168715 τ x β β' a a' u
  exact key (Submodule.mul_mem_mul hf hg)

theorem v841465 {S' : Finset (Fin n)} : (1 : w421579 → ℂ) ∈ w133640 τ w421579 x 0 0 S' := by
  have h := w809505 τ w421579 x (S' := S') (D := 0) (E := 0) (0 : Fin 8 → ℕ) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => le_refl _)
  convert h using 1
  funext u
  simp [mono, w595827]

theorem v027533 {S' : Finset (Fin n)} {p : w421579 → ℂ} (hp : p ∈ w133640 τ w421579 x 1 1 S') (m : ℕ) :
    p ^ m ∈ w133640 τ w421579 x m m S' := by
  induction m with
  | zero => simpa using v841465 τ w421579 x
  | succ m ih =>
    rw [pow_succ]
    exact w322266 τ w421579 x ih hp

theorem w548865 {E : ℕ} {S' : Finset (Fin n)} (j : Fin 8) :
    (fun u : w421579 => ((x u j : ℤ) : ℂ)) ∈ w133640 τ w421579 x 1 E S' := by
  have h := w809505 τ w421579 x (S' := S') (D := 1) (E := E) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) 0 (fun _ _ => rfl)
    (fun _ => Nat.zero_le _)
  convert h using 1
  funext u
  simp [mono, w595827, Pi.single_apply]

theorem w408523 {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n) (hk : k ∈ S') :
    (fun u : w421579 => ((x u j : ℤ) : ℂ) * τ u k) ∈ w133640 τ w421579 x 1 1 S' := by
  have h := w809505 τ w421579 x (S' := S') (D := 1) (E := 1) (Pi.single j 1) (by simp [Finset.Nat.mem_antidiagonalTuple]) (Pi.single k 1)
    (fun l hl => by
      have : l ≠ k := fun h => hl (h ▸ hk)
      simp [this])
    (fun l => by
      by_cases hl : l = k
      · subst hl; simp
      · simp [hl])
  convert h using 1
  funext u
  simp [mono, w595827, Pi.single_apply]

theorem w892240 {S' : Finset (Fin n)} (j : Fin 8) (k : Fin n)
    (hk : k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ w421579, τ u k = w) :
    (fun u : w421579 => ((x u j : ℤ) : ℂ) * τ u k) ∈ w133640 τ w421579 x 1 1 S' := by
  rcases hk with hk | ⟨w, hw⟩
  · exact w408523 τ w421579 x j k hk
  · have h := Submodule.smul_mem _ w (w548865 τ w421579 x (E := 1) (S' := S') j)
    convert h using 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hw u u.2, mul_comm]

theorem w724286 (β : Fin 8 → ℕ) (a : Fin n → ℕ) (v : Fin n) (u : ℂ) :
    mono τ x β a u = mono τ x β (Function.update a v 0) u * τ u v ^ (a v) := by
  unfold mono
  rw [Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ a k),
    Fintype.prod_eq_mul_prod_compl v (fun k => τ u k ^ Function.update a v 0 k)]
  have h : ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ Function.update a v 0 k =
      ∏ k ∈ ({v}ᶜ : Finset (Fin n)), τ u k ^ a k := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (by simpa using hk)]
  rw [h]
  simp only [Function.update_self, pow_zero, one_mul]
  ring

theorem w950732 {S' : Finset (Fin n)} (v : Fin n) {p p' p'' : w421579 → ℂ}
    (hp : p ∈ w133640 τ w421579 x 1 1 S') (hp' : p' ∈ w133640 τ w421579 x 1 1 S') (hp'' : p'' ∈ w133640 τ w421579 x 1 1 S')
    (hrel : ∀ u : w421579, p u * τ u v ^ 2 = p' u * τ u v + p'' u) (m : ℕ) :
    ∃ A ∈ w133640 τ w421579 x m m S', ∃ B ∈ w133640 τ w421579 x m m S',
      ∀ u : w421579, p u ^ m * τ u v ^ m = A u + B u * τ u v := by
  induction m with
  | zero =>
    refine ⟨1, v841465 τ w421579 x, 0, Submodule.zero_mem _, fun u => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨A, hA, B, hB, hAB⟩ := ih
    refine ⟨B * p'', w322266 τ w421579 x hB hp'', A * p + B * p',
      Submodule.add_mem _ (w322266 τ w421579 x hA hp) (w322266 τ w421579 x hB hp'), fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.add_apply]
    linear_combination (p u * τ u v) * hAB u + B u * hrel u

theorem w442615 (V W : Submodule ℂ (w421579 → ℂ)) (c w393737 : w421579 → ℂ) (hc : ∀ u, c u ≠ 0)
    (h : V.map (LinearMap.mulLeft ℂ c) ≤ W ⊔ W.map (LinearMap.mulLeft ℂ w393737)) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ W := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro f g hfg
    funext u
    have := congrFun hfg u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply] at this
    exact mul_left_cancel₀ (hc u) this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj V)]
  calc Module.finrank ℂ (V.map (LinearMap.mulLeft ℂ c))
      ≤ Module.finrank ℂ ↥(W ⊔ W.map (LinearMap.mulLeft ℂ w393737)) := Submodule.finrank_mono h
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ (W.map (LinearMap.mulLeft ℂ w393737)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℂ W + Module.finrank ℂ W :=
        Nat.add_le_add_left (Submodule.finrank_map_le _ _) _
    _ = 2 * Module.finrank ℂ W := by ring

theorem w524000 {ι : Type} [DecidableEq ι] (s : Finset ι) (N : ι → Submodule ℂ (w421579 → ℂ)) :
    ∀ V : Submodule ℂ (w421579 → ℂ), V ≤ ⨆ i ∈ s, N i →
      Module.finrank ℂ V ≤ ∑ i ∈ s, Module.finrank ℂ (N i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V hV
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, le_bot_iff] at hV
    subst hV
    simp
  | insert a s ha ih =>
    intro V hV
    rw [Finset.iSup_insert] at hV
    rw [Finset.sum_insert ha]
    calc Module.finrank ℂ V ≤ Module.finrank ℂ ↥(N a ⊔ ⨆ i ∈ s, N i) := Submodule.finrank_mono hV
      _ ≤ Module.finrank ℂ (N a) + Module.finrank ℂ ↥(⨆ i ∈ s, N i) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ _ := Nat.add_le_add_left (ih _ le_rfl) _

theorem w713628 (D E : ℕ) (S' : Finset (Fin n)) :
    Module.finrank ℂ (w133640 τ w421579 x D E S') ≤
      (E + 1) ^ S'.card * Module.finrank ℂ (w133640 τ w421579 x D 0 ∅) := by
  classical
  let A : Finset (Fin n → ℕ) :=
    Fintype.piFinset (fun k => if k ∈ S' then Finset.range (E + 1) else {0})
  let N : (Fin n → ℕ) → Submodule ℂ (w421579 → ℂ) := fun a =>
    (w133640 τ w421579 x D 0 ∅).map (LinearMap.mulLeft ℂ (fun u : w421579 => ∏ k, τ u k ^ a k))
  have hle : w133640 τ w421579 x D E S' ≤ ⨆ a ∈ A, N a := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, hβ, a, ha, w931121, rfl⟩
    have w772803 : a ∈ A := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases hk : k ∈ S'
      · simp only [hk, if_true, Finset.mem_range]
        exact Nat.lt_succ_of_le (w931121 k)
      · simp only [hk, if_false, Finset.mem_singleton]
        exact ha k hk
    refine Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem w772803 ?_)
    refine ⟨fun u : w421579 => mono τ x β 0 (u : ℂ),
      w809505 τ w421579 x β hβ 0 (fun _ _ => rfl) (fun _ => le_refl _), ?_⟩
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, mono, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, mul_one]
    ring
  calc Module.finrank ℂ (w133640 τ w421579 x D E S') ≤ ∑ a ∈ A, Module.finrank ℂ (N a) :=
        w524000 w421579 A N _ hle
    _ ≤ ∑ _a ∈ A, Module.finrank ℂ (w133640 τ w421579 x D 0 ∅) :=
        Finset.sum_le_sum (fun a _ => Submodule.finrank_map_le _ _)
    _ = A.card * Module.finrank ℂ (w133640 τ w421579 x D 0 ∅) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (E + 1) ^ S'.card * Module.finrank ℂ (w133640 τ w421579 x D 0 ∅) := by
        congr 1
        rw [Fintype.card_piFinset]
        have hc : ∀ k, (if k ∈ S' then Finset.range (E + 1) else ({0} : Finset ℕ)).card =
            if k ∈ S' then E + 1 else 1 := by
          intro k
          split_ifs <;> simp
        simp only [hc]
        rw [Fintype.prod_ite_mem, Finset.prod_const]

theorem w325211 (a b : ℤ) (t : ℂ) (ht : 0 < t.im) (h : (a : ℂ) * t + b = 0) : a = 0 ∧ b = 0 := by
  have w588651 : (a : ℝ) * t.im = 0 := by simpa using congrArg Complex.im h
  have ha : a = 0 := by
    rcases mul_eq_zero.1 w588651 with h1 | h1
    · exact_mod_cast h1
    · linarith
  subst ha
  refine ⟨rfl, ?_⟩
  simpa using h

end

end w099071.H.w425081

namespace w099071.H

open w099071.H.w425081

theorem w062789 : w819509 := by
  intro n τ w421579 x S' v D E hq
  obtain ⟨p, p', p'', hp, hp', hp'', w713276, hrel⟩ := hq
  refine w442615 w421579 _ (w133640 τ w421579 x (D + E) (2 * E) S') (p ^ E) (fun u : w421579 => τ u v)
    (fun u => pow_ne_zero _ (w713276 u)) ?_
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨β, hβ, a, ha, w931121, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := w950732 τ w421579 x v hp hp' hp'' hrel (a v)
  have hm : a v ≤ E := w931121 v
  set g' : w421579 → ℂ := fun u => mono τ x β (Function.update a v 0) (u : ℂ) with hg'
  have w162739 : g' ∈ w133640 τ w421579 x D E S' := by
    refine w809505 τ w421579 x β hβ _ (fun k hk => ?_) (fun k => ?_)
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]
        exact ha k (by simp [hkv, hk])
    · by_cases hkv : k = v
      · subst hkv; simp
      · rw [Function.update_of_ne hkv]; exact w931121 k
  have w772245 := v027533 τ w421579 x hp (E - a v)
  have h1 : g' * p ^ (E - a v) * A ∈ w133640 τ w421579 x (D + E) (2 * E) S' :=
    w346428 τ w421579 x (w322266 τ w421579 x (w322266 τ w421579 x w162739 w772245) hA) (by omega) (by omega)
  have h2 : g' * p ^ (E - a v) * B ∈ w133640 τ w421579 x (D + E) (2 * E) S' :=
    w346428 τ w421579 x (w322266 τ w421579 x (w322266 τ w421579 x w162739 w772245) hB) (by omega) (by omega)
  have heq : (LinearMap.mulLeft ℂ (p ^ E)) (fun u : w421579 => mono τ x β a (u : ℂ)) =
      g' * p ^ (E - a v) * A + (LinearMap.mulLeft ℂ (fun u : w421579 => τ u v)) (g' * p ^ (E - a v) * B) := by
    funext u
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply, hg']
    rw [w724286 τ x β a v]
    have w462571 : p u ^ E = p u ^ (E - a v) * p u ^ a v := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [w462571]
    linear_combination (mono τ x β (Function.update a v 0) (u : ℂ) * p u ^ (E - a v)) * hAB u
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact Submodule.add_mem_sup h1 (Submodule.mem_map_of_mem h2)

theorem w430254 : w621704 := by
  intro n τ w421579 x s i k v S' w573381 w588651 hrel w890153 hk hi
  have w536605 : ∀ a b : Fin 2, (fun u : w421579 => ((w702151 s (x u) a b : ℤ) : ℂ)) ∈ w133640 τ w421579 x 1 1 S' :=
    fun a b => w548865 τ w421579 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩
  have w631336 : ∀ (a b : Fin 2) (w : Fin n), (w ∈ S' ∨ ∃ c : ℂ, ∀ u ∈ w421579, τ u w = c) →
      (fun u : w421579 => ((w702151 s (x u) a b : ℤ) : ℂ) * τ u w) ∈ w133640 τ w421579 x 1 1 S' :=
    fun a b w hw => w892240 τ w421579 x ⟨4 * s.val + 2 * a.val + b.val, by omega⟩ w hw
  by_cases hik : i = k
  ·
    subst hik
    have w731994 : v = i := by rcases w573381 with h | h <;> exact h
    subst w731994
    refine ⟨fun u : w421579 => ((w702151 s (x u) 1 0 : ℤ) : ℂ),
      fun u : w421579 => ((w702151 s (x u) 0 0 : ℤ) : ℂ) - ((w702151 s (x u) 1 1 : ℤ) : ℂ),
      fun u : w421579 => ((w702151 s (x u) 0 1 : ℤ) : ℂ), w536605 1 0, Submodule.sub_mem _ (w536605 0 0) (w536605 1 1),
      w536605 0 1, ?_, ?_⟩
    · intro u h0
      have hr := (hrel u u.2).2
      have w918091 : ((w702151 s (x u) 1 0 : ℤ) : ℂ) = 0 := h0
      have hc : w702151 s (x u) 1 0 = 0 := by exact_mod_cast w918091
      rw [w918091] at hr
      have h' : ((w702151 s (x u) 0 0 - w702151 s (x u) 1 1 : ℤ) : ℂ) * τ u v + ((w702151 s (x u) 0 1 : ℤ) : ℂ) = 0 := by
        push_cast
        linear_combination hr
      obtain ⟨w437290, hb⟩ := w325211 _ _ _ (w588651 u u.2).1 h'
      apply w890153 rfl u u.2
      refine ⟨w702151 s (x u) 0 0, ?_⟩
      rw [Matrix.scalar_apply]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hc, hb]
      omega
    · intro u
      have hr := (hrel u u.2).2
      simp only
      linear_combination -hr
  · rcases w573381 with rfl | rfl
    ·
      have w860707 := hi hik rfl
      refine ⟨(fun u : w421579 => ((w702151 s (x u) 0 0 : ℤ) : ℂ)) - (fun u : w421579 => ((w702151 s (x u) 1 0 : ℤ) : ℂ) * τ u k),
        (fun u : w421579 => ((w702151 s (x u) 1 1 : ℤ) : ℂ) * τ u k) - (fun u : w421579 => ((w702151 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.sub_mem _ (w536605 0 0) (w631336 1 0 k w860707),
        Submodule.sub_mem _ (w631336 1 1 k w860707) (w536605 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.sub_apply] at h0
        have h' : ((-w702151 s (x u) 1 0 : ℤ) : ℂ) * τ u k + ((w702151 s (x u) 0 0 : ℤ) : ℂ) = 0 := by
          push_cast
          linear_combination h0
        obtain ⟨hc, ha⟩ := w325211 _ _ _ (w588651 u u.2).2 h'
        have w557112 := (hrel u u.2).1
        rw [Matrix.det_fin_two] at w557112
        have hc' : w702151 s (x u) 1 0 = 0 := by omega
        rw [ha, hc'] at w557112
        simp at w557112
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.sub_apply, Pi.zero_apply, add_zero]
        linear_combination τ u v * hr
    ·
      have hic := hk hik rfl
      refine ⟨(fun u : w421579 => ((w702151 s (x u) 1 0 : ℤ) : ℂ) * τ u i) + (fun u : w421579 => ((w702151 s (x u) 1 1 : ℤ) : ℂ)),
        (fun u : w421579 => ((w702151 s (x u) 0 0 : ℤ) : ℂ) * τ u i) + (fun u : w421579 => ((w702151 s (x u) 0 1 : ℤ) : ℂ)),
        0, Submodule.add_mem _ (w631336 1 0 i hic) (w536605 1 1),
        Submodule.add_mem _ (w631336 0 0 i hic) (w536605 0 1), Submodule.zero_mem _, ?_, ?_⟩
      · intro u h0
        simp only [Pi.add_apply] at h0
        obtain ⟨hc, hd⟩ := w325211 _ _ _ (w588651 u u.2).1 h0
        have w557112 := (hrel u u.2).1
        rw [Matrix.det_fin_two, hc, hd] at w557112
        simp at w557112
      · intro u
        have hr := (hrel u u.2).2
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        linear_combination -(τ u v) * hr

end w099071.H
