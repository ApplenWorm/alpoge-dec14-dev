import P.M89658
import P.M40766

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (v405171)
open w439130.G (w036615 w536022)

namespace w695697
variable {A : v166225} {n : ℕ} (K : v479324 A n)

theorem w758218 (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [v479324.row, K.w588876]

theorem w461304 {σ : Type} [DecidableEq σ] [v190655 σ] (α γ : σ) :
    K.w581994 σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [v479324.w581994]
  split_ifs <;> simp [w758218]

theorem w649842 {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] (α : σ) (v : σ × K.C → ℤ) :
    v489398 (K.w581994 σ) α v = ∑ I, K.row (v190655.int α) I * (v (α, I) : A.v129527) := by
  simp only [v489398, v479324.w581994, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem w025418 {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] {α : σ}
    (h : v190655.int α = true) (v : σ × K.C → ℤ) : v489398 (K.w581994 σ) α v = v (α, ∅) := by
  simp [w649842, v479324.row, h]

theorem w972684 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    v489398 (w025540 top bot e w) α v = v489398 w α v + ∑ β with top β = α, e β * v489398 w (bot β) v := by
  simp only [v489398, w025540, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem w405078 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : w759218 top bot c v l = v l := by
  simp [w759218, h]

theorem w393734 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    w759218 top bot c' (w759218 top bot c v) = w759218 top bot (c + c') v := by
  funext l
  simp only [w759218, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem w051061 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : w759218 top bot 0 v = v := by
  funext l
  simp [w759218]

theorem w980524 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : w446596 (w759218 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨w759218 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [w759218, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [w393734 h, neg_add_cancel, w051061]

theorem v934686 {σ B : Type} [v190655 σ] {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [v190655 σ] {B : Type} [Fintype B]

theorem w399688 {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : v489398 (K.w581994 σ) α (w759218 top bot c v) =
      v489398 (K.w581994 σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.v129527) := by
  rw [w649842, w649842]
  simp only [w759218, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [v479324.val, Finset.sum_mul, v479324.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem w527182 {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.v129527) : w673423 (w759218 top bot c) (w025540 top bot e (K.w581994 σ))
      (w025540 top bot (fun β => e β + K.val (c β)) (K.w581994 σ)) := by
  refine ⟨w980524 (v934686 hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), v489398 (K.w581994 σ) (bot β) u = u (bot β, ∅) :=
    fun β u => w025418 K (hk β).2 u
  have hs : ∀ β, w759218 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    w405078 top bot c v fun β' => v934686 hk β' β
  rw [w972684, w972684, w399688 K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [v190655 σ] in
theorem w368064 {𝒜 : Type} (P : A.w682678) (w : σ → 𝒜 → A.v129527)
    (h : ∀ g : σ → w357961.w080701.w702044 P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    w999350 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem w880839 {σ : Type} [Finite σ] [DecidableEq σ] [v190655 σ] {top bot : B → σ}
    (hk : ∀ β, v190655.int (top β) = false ∧ v190655.int (bot β) = true) (e : B → A.v129527) (P : A.w682678) :
    w999350 P (w025540 top bot e (K.w581994 σ)) := by
  have hbot : ∀ (β : B) (γ : σ), v190655.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), v190655.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine w368064 P _ fun g hg => ?_
  have h1 : ∀ γ, v190655.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [w025540, w461304, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : v190655.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [w025540, w461304, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : v190655.int α
    · simp [h1 α hα']
    · simp [w025540, w461304, Ne.symm hα, htop _ α hα']
  · simp

theorem w017740 : w794169 K σ where
  frame P := by
    refine w368064 P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [w461304, Ne.symm hα]) (by simp)] at this
    simpa [w461304] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change v489398 (K.w581994 σ) (f β) v = _
    rw [w649842, w649842, hk]
    rfl
  add α γ u w713276 hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨w038678 (w137006 α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [w038678, w137006, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [w038678, w137006, Function.update_apply, w713276.symm]
      · simp [w038678, w137006, Function.update_apply, h1]
    · simp only [w972684, w649842]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, w038678, w137006,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [w038678, w137006, hβ, Ne.symm hβ]
  w381272 top bot c hsep := by
    refine ⟨fun v => ?_, w980524 (fun β β' => hsep.2 β β') c, fun hk e => w527182 K hk c e⟩
    rw [w393734 (fun β β' => hsep.2 β β'), add_neg_cancel, w051061]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem w430177 (z : ι → K.C → ℤ) : w346892 K dep z = w025540 (fun β : w036615 dep => ((β, false) : w536022 dep))
    (fun β => (β, true)) (fun β => K.val (z (w439130.G.w036615.v153197 β))) (K.w581994 (w536022 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [w346892, w439130.G.v099498, w025540]

theorem v854966 (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [v479324.val, add_mul, Finset.sum_add_distrib]

end w695697

open w695697 in
theorem w834412 : w792468 := by
  intro A n K
  refine ⟨fun σ _ _ _ => w017740 K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : w036615 dep, v190655.int (((β, false) : w536022 dep)) = false ∧
      v190655.int (((β, true) : w536022 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := v934686 hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, w430177 K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [w346892, w439130.G.v099498, v479324.val]
  · funext v l
    simp [w093002, w759218]
  · simp only [w093002]
    rw [w393734 hsep]
    have h0 : ((fun β : w036615 dep => z (w439130.G.w036615.v153197 β)) + fun β => (-z) (w439130.G.w036615.v153197 β)) = 0 := by
      funext β I
      simp
    rw [h0, w051061]
  · have he : (fun β : w036615 dep => K.val ((z' + z) (w439130.G.w036615.v153197 β))) =
        fun β => K.val (z' (w439130.G.w036615.v153197 β)) + K.val (z (w439130.G.w036615.v153197 β)) := by
      funext β
      rw [Pi.add_apply, v854966]
    rw [w430177, w430177, he]
    exact w527182 K hk _ _
  · rw [w430177]
    exact w880839 K hk _ P

end w439130.w906888.w682013.v992012
