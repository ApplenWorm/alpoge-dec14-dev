import P.M69025
import P.M52838
import P.M46529

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : w209440 k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


private theorem w625295 {p : ℂ[X]} (hp : p.Monic) {Y : ℂ} : Y ∈ p.rootSet ℂ ↔ p.IsRoot Y := by
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact and_iff_right hp.ne_zero

theorem w843936 (u : w209440 k d) (Δ : MvPolynomial (Fin 1) ℂ) (ξ : Fin 1 → ℂ) :
    (w349048 u Δ).v288850 ξ = u.w482450 {ξ 0} := by
  ext z
  simp only [w166840.v288850, w349048, w209440.w482450, mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, mem_preimage,
    mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  exact and_comm

theorem w599689 (hF : w443776) {γ : ℕ} (hB : w060579 B γ) (hk : 0 < k) (hφ : w371391 k φ.1)
    (hf : w371391 (k + 1) f.1) (he : v294300 u.1 φ f = 0) (hb : v359387 φ b)
    (hx : ∀ z ∈ u.w482450 univ, x z φ = z.1 ∧ x z f = z.2) : w449565 φ f b u x := by
  obtain ⟨-, -, hfin, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨w473490, hT⟩ := hu d u he
  exact ⟨hk, hb, hfin, w473490, fun T => (hT T).1, fun T => (hT T).2.1, fun T => (hT T).2.2, hx⟩

theorem w490146 (hF : w443776) {γ : ℕ} (hB : w060579 B γ) (hk : 0 < k) (hφ : w371391 k φ.1)
    (hf : w371391 (k + 1) f.1) (he : v294300 u.1 φ f = 0) :
    ∃ (b : Fin k → B) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), w449565 φ f b u x := by
  classical
  obtain ⟨⟨b, hb⟩, -, -, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨w473490, hT⟩ := hu d u he
  have hw : ∀ z ∈ u.w482450 univ, ∃ w : B →ₐ[ℂ] ℂ, w φ = z.1 ∧ w f = z.2 := fun z hz =>
    ((hT z.1).2.2 hz.2.1).surjOn ((w625295 (hT z.1).1).2 hz.2.2)
  obtain ⟨T, hs⟩ := w473490.exists
  obtain ⟨Y, hY⟩ := IsAlgClosed.exists_root (u.F T) (natDegree_pos_iff_degree_pos.1 ((hT T).2.1.symm ▸ hk)).ne'
  obtain ⟨w₀, -⟩ := hw (T, Y) ⟨mem_univ _, hs, hY⟩
  refine ⟨b, fun z => if h : z ∈ u.w482450 univ then (hw z h).choose else w₀,
    w599689 hF hB hk hφ hf he hb fun z hz => ?_⟩
  rw [dite_eq_left hz]
  exact (hw z hz).choose_spec

theorem w449565.w567692 (H : w449565 φ f b u x) {T : ℂ} (hT : (u.F T).Separable) : (w715738 φ T).ncard = k := by
  refine (H.bijOn T hT).ncard_eq.trans (Eq.trans ?_ (H.natDegree T))
  rw [← card_rootSet_eq_natDegree (K := ℂ) hT (IsAlgClosed.splits _), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

theorem w449565.w497052 (H : w449565 φ f b u x) {w : B →ₐ[ℂ] ℂ} (hw : (u.F (w φ)).Separable) :
    (w φ, w f) ∈ u.w482450 univ ∧ x (w φ, w f) = w := by
  have hb := H.bijOn _ hw
  have hz : (w φ, w f) ∈ u.w482450 univ :=
    ⟨mem_univ _, hw, (w625295 (H.monic _)).1 (hb.mapsTo (x := w) rfl)⟩
  exact ⟨hz, hb.injOn (H.point _ hz).1 rfl (H.point _ hz).2⟩

theorem w449565.w601112 (H : w449565 φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    BijOn x (u.w482450 {T}) (w715738 φ T) := by
  have hp : ∀ z ∈ u.w482450 {T}, x z φ = z.1 ∧ x z f = z.2 := fun z hz => H.point z ⟨mem_univ _, hz.2⟩
  refine ⟨fun z hz => (hp z hz).1.trans hz.1, fun z hz z' hz' e => Prod.ext ?_ ?_, fun w hw => ?_⟩
  · rw [← (hp z hz).1, e, (hp z' hz').1]
  · rw [← (hp z hz).2, e, (hp z' hz').2]
  · obtain rfl : w φ = T := hw
    obtain ⟨hz, e⟩ := H.w497052 hT
    exact ⟨(w φ, w f), ⟨rfl, hz.2⟩, e⟩

theorem w449565.v500185 (H : w449565 φ f b u x) {y : B} (h : ∀ z ∈ u.w482450 univ, x z y = 0) : y = 0 := by
  obtain ⟨q, hq, -⟩ := H.basis y
  have h₀ : ∀ᶠ T in Filter.cofinite, ∀ a, (q a).IsRoot T := H.cofinite.mono fun T hT a => by
    refine congrFun (H.basis.w174208 (c := fun a => (q a).eval T) H.pos (H.w567692 hT) fun w hw => ?_) a
    obtain ⟨z, hz, rfl⟩ := (H.w601112 hT).surjOn hw
    rw [← w851885 hw, ← hq]
    exact h z ⟨mem_univ _, hz.2⟩
  have h₁ : ∀ a, q a = 0 := fun a =>
    eq_zero_of_infinite_isRoot _ (infinite_of_finite_compl (h₀.mono fun _ hT => hT a))
  simp [hq, h₁]

theorem w449565.w625975 (H : w449565 φ f b u x) : ∃ N : ℂ[X], (∀ T, (u.F T).Separable → N.eval T ≠ 0) ∧
    ∀ y, ∃ P : Fin k → ℂ[X], ∀ z ∈ u.w482450 univ, N.eval z.1 * x z y = ∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ) := by
  obtain ⟨N, hN⟩ := H.basis.w227578 fun i => f ^ (i : ℕ)
  refine ⟨N.det, fun T hT e => ?_, fun y => ?_⟩
  · obtain ⟨w, hw, hr⟩ := w311384 H.pos (H.w567692 hT)
    have hm : ∀ i, w i ∈ w715738 φ T := fun i => hr ▸ mem_range_self i
    have hd := v937275 hm hN
    rw [e, zero_mul] at hd
    refine Matrix.det_vandermonde_ne_zero_iff.2
      (fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij) : Function.Injective fun i => w i f) ?_
    rw [← hd]
    congr 1
    ext i a
    simp [Matrix.vandermonde_apply]
  · obtain ⟨q, hq, -⟩ := H.basis y
    refine ⟨fun i => (N.updateRow i q).det, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := H.point z hz
    have e := congrArg (x z) (w932788 hN hq)
    rw [w851885 h₁, map_mul, w801214, h₁] at e
    simpa only [map_pow, h₂] using e

theorem w449565.v166257 (H : w449565 φ f b u x) (y : B) : ContinuousOn (fun z => x z y) (u.w482450 univ) := by
  obtain ⟨N, hN, hP⟩ := H.w625975
  obtain ⟨P, hP⟩ := hP y
  have hc : ContinuousOn (fun z : ℂ × ℂ => (∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ)) / N.eval z.1) (u.w482450 univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hN _ hz.2.1
  exact hc.congr fun z hz => (eq_div_iff (hN _ hz.2.1)).2 ((mul_comm _ _).trans (hP z hz))

end w439130.w705092.w742786
