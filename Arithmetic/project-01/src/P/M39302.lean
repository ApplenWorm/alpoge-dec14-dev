module
public import P.M69832
public import P.M54836
public import P.M36105
public import P.M82447
public import P.M46201

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.w611278 w439130.v587466 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

def w962195 (G : ℕ → ℕ) (s N w757149 : ℕ) : ℕ := N * w757149 * (G (2 * G (G (2 * G s ^ 2))))!

set_option maxHeartbeats 400000 in
theorem w770551 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {s : ℕ}
    (T : w651927 g M) (hs : w284411 T s) {N : ℕ} (hN : 0 < N) (w679712 : N ∣ (G s)!)
    {F : w558219 T.cone.w708171 (w660187 g) g} (hF : T.w505523 N F)
    (w721131 : ∀ a, ∃ c, F.coord a = w907575 M c) (hcard : card F.w069212 ≤ s) (i : F.Open)
    (a c : F.w069212) (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] v108557 (w660187 g) (F.den i)) L]
    [Algebra (v108557 (w660187 g) (F.den i)) L] (S : Submonoid (k ⊗[ℤ] v108557 (w660187 g) (F.den i))) [IsLocalization S L]
    (hk : ((G (2 * G (G (2 * G s ^ 2))))! : k) ≠ 0)
    (w482950 : ∀ b : v108557 (w660187 g) (F.den i), algebraMap (v108557 (w660187 g) (F.den i)) L b = algebraMap (k ⊗[ℤ] v108557 (w660187 g) (F.den i)) L (1 ⊗ₜ b))
    (x : w667821 (v108557 (w660187 g) (F.den i)) F.coord c) (hx : (x : w660187 g) = F.coord a / F.coord c) :
    (1 : L) ⊗ₜ[v108557 (w660187 g) (F.den i)] x ∈ nonZeroDivisors (L ⊗[v108557 (w660187 g) (F.den i)] w667821 (v108557 (w660187 g) (F.den i)) F.coord c) := by
  obtain ⟨τ, _, y, hy, ι, _, w, π, hw, hπ, w441061, hl⟩ :=
    w928969 hG hT T hs hN w679712 hF w721131 hcard i c
  choose l hla w308160 using hl
  obtain rfl : π (X (l a)) = x := Subtype.ext ((hla a).trans hx.symm)
  have H : ∀ (k' : Type) [Field k'], ((G (2 * G (G (2 * G s ^ 2))))! : k') ≠ 0 →
      (1 : k') ⊗ₜ[ℤ] π (X (l a)) ∈ nonZeroDivisors (k' ⊗[ℤ] w667821 (v108557 (w660187 g) (F.den i)) F.coord c) :=
    fun k' _ hk' => w254563 hG hT.2.2.1 hT.2.1.2.2.2.2.2.2.1
      (w198150.mk (w660187 g) τ y hy) w hw π hπ w441061 (l a) (w308160 a) k' hk'
  exact w342503 H k L S hk w482950

theorem w135808 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {s : ℕ} (T : w651927 g M)
    (hs : w284411 T s) {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (w679712 : N ∣ (G s)!)
    {F : w558219 T.cone.w708171 (w660187 g) g} (hF : T.w505523 N F)
    (w721131 : ∀ a, ∃ c, F.coord a = w907575 M c) (hcard : card F.w069212 ≤ s) :
    ∀ p : ℕ, p.Prime → w962195 G s N F.w757149 < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.v760493 k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.w542244 T.root ω ∧
        (∀ P, ρ.red (T.cone.w353766 P) = π (map (Int.castRingHom k) P)) ∧
        ∀ d, ∀ x ∈ ρ.grade d, ∃ P, P.IsWeightedHomogeneous T.cone.v668546 d ∧ π P = x := by
  classical
  intro p hp hpp k _ _ ω hω
  have hpos : 0 < w962195 G s N F.w757149 :=
    Nat.mul_pos (Nat.mul_pos hN hF.w837574) (Nat.factorial_pos _)
  have hcast : ((w962195 G s N F.w757149 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [w962195, Nat.cast_mul, ne_eq, mul_eq_zero, not_or] at hcast
  obtain ⟨⟨w624311, w373821⟩, hnk⟩ := hcast
  have w740497 : ¬p ∣ T.N₀ := fun h => w624311 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp w740497 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.w054517 p hp w740497).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have w432456 : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, w225853⟩ := T.cone.w935515 T.w892132 hsep w432456
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.v668546) := weightedGradedAlgebra k T.cone.v668546
  have w513829 := T.cone.w220516 ω T.w950674
  have hden : ∀ i, T.cone.w267278 T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, w651927.v796865, Cone.w604583]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr w624311)
      fun h => hch _ (T.w825449 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.w542244 T.root ω
    red := T.cone.w267278 T.root ω
    grade := w975817 (weightedHomogeneousSubmodule k T.cone.v668546) (T.cone.w542244 T.root ω)
    w582376 := w248514 _ _ w513829
    w195292 := ?adjoin
    w851562 := ?w812501
    w396136 := w373821
    w738438 := hden
    w384605 := ?jacobian
    w044104 := ?w044104
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun P => rfl, fun d c hc => T.cone.w649704 hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.w353766 (X v), by
        rw [Cone.w942866, MvPolynomial.map_X]⟩)
  case w812501 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.w057380 hF.w465943 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (w183140 _ hG))
  case jacobian =>
    intro f
    rw [hF.w295366, Cone.w942866]
    exact fun h => hW _ (hF.w945849 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case w044104 =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.w542244 T.root ω)
        (N : k)) := (IsUnit.mk0 _ w624311).map _
    obtain ⟨a, ha⟩ := hxy (hF.w131944.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.w131944.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, w651927.v796865, Cone.w604583, mul_pow,
      mul_assoc] at ha hb
    have w870564 := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have w801027 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp w870564.2).1
    exact w620403 (fun h => hch T.k₁ (T.w825449 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) w801027 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : v108557 (w660187 g) (F.den i), ∃ (m : ℕ) (r : T.cone.w708171),
        algebraMap T.cone.w708171 _ (F.den i) ^ m * b = algebraMap T.cone.w708171 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := w574431
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.w459497 he w225853 (F.den i) hB (hden i) L hL
    exact w770551 hG hT T hs hN w679712 hF w721131 hcard i a c k L S hnk hcomp _ rfl

end w439130.w611278.w808686
