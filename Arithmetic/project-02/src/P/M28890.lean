import P.M08416

noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888

namespace w098176

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type}

theorem w091301 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : k (eval₂ (Int.castRingHom A) g f) = eval₂ (Int.castRingHom B) (k ∘ g) f := by
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w588342 (l : ι) (j : ℕ) :
    (w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff j = if h : j < n then X ⟨(l, j), h⟩ else 0 := rfl

theorem w505630 {S : Type} [CommRing S] [Algebra (w080701.w702044 p) S] (z : w300491 p ι S) (v : v973332 fun _ : ι => n) :
    ev (w080701.w702044 p) (fun _ : ι => n) z (X v) = (z v.1.1).coeff v.1.2 := by
  simp [ev]

theorem w143243 (z : ι → v608917 p) (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < n) :
    ev (w080701.w702044 p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j := by
  have h1 : ev (w080701.w702044 p) (fun _ : ι => n) z ((symbol p n f).coeff j) =
      (WittVector.map (ev (w080701.w702044 p) (fun _ : ι => n) z).toRingHom (symbol p n f)).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  have key : ∀ w : v608917 p, w.coeff j = (WittVector.truncate (p := p) n w).coeff ⟨j, hj⟩ := fun w =>
    (WittVector.coeff_truncate w ⟨j, hj⟩).symm
  rw [h1, key, key (aeval z f), symbol, w091301, w091301, aeval_def, algebraMap_int_eq,
    w091301]
  congr 2
  funext l
  ext i
  simp only [Function.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, w588342, dif_pos i.2]
  exact w505630 z ⟨(l, i), i.2⟩

theorem w304447 (f : MvPolynomial ι ℤ) : w899055 p n f =
    eval₂ (Int.castRingHom _) (fun l => (w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff 0 ^ p ^ (n - 1)) f := by
  rw [w899055, w199037, aeval_def, eval₂_map]
  congr 1

theorem w720302 (hn : 0 < n) (z : ι → v608917 p) (f : MvPolynomial ι ℤ) :
    ev (w080701.w702044 p) (fun _ : ι => n) z (w899055 p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  have h1 : (aeval z f).coeff 0 ^ p ^ (n - 1) =
      iterateFrobenius (w080701.w702044 p) p (n - 1) (WittVector.constantCoeff (aeval z f)) := by
    rw [iterateFrobenius_def]
    rfl
  have h2 := w091301 (ev (w080701.w702044 p) (fun _ : ι => n) z).toRingHom
    (fun l => (w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff 0 ^ p ^ (n - 1)) f
  rw [h1, w304447, aeval_def, algebraMap_int_eq, w091301, w091301]
  refine h2.trans ?_
  congr 1
  funext l
  change ev (w080701.w702044 p) (fun _ : ι => n) z ((w317477 p (fun _ : ι => n) (w080701.w702044 p) l).coeff 0 ^ p ^ (n - 1)) =
    iterateFrobenius (w080701.w702044 p) p (n - 1) ((z l).coeff 0)
  rw [map_pow, w588342, dif_pos hn, iterateFrobenius_def]
  exact congrArg (· ^ p ^ (n - 1)) (w505630 z ⟨(l, 0), hn⟩)

theorem w858543 {κ : Type} {k : ℕ} {ρ : κ → MvPolynomial ι ℤ} (z : ι → v608917 p) (hz : ∀ i, aeval z (ρ i) = 0)
    {P : w090445 p n ι} (hP : P ∈ w712334 p n k ρ) : ev (w080701.w702044 p) (fun _ : ι => n) z P = 0 := by
  have hle : w712334 p n k ρ ≤ LinearMap.ker (ev (w080701.w702044 p) (fun _ : ι => n) z).toLinearMap := by
    rw [w712334]
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    rw [w783971, Submodule.mem_map] at ha
    obtain ⟨G, hG, rfl⟩ := ha
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul, AlgHom.toLinearMap_apply]
    have hcomp : ev (w080701.w702044 p) (fun _ : ι => n) z (ev (w080701.w702044 p) (fun _ : κ => n)
        (fun i => symbol p n (ρ i)) G) = aeval (fun _ => (0 : w080701.w702044 p)) G := by
      rw [ev, ← AlgHom.comp_apply, ev, comp_aeval]
      congr 2
      funext v
      exact (w143243 (n := n) (j := v.1.2) z (ρ v.1.1) v.2).trans (by rw [hz, WittVector.zero_coeff])
    rw [hcomp, aeval_zero', Algebra.algebraMap_self, RingHom.id_apply]
    have h0 : constantCoeff G = 0 := by
      rw [constantCoeff_eq]
      by_contra h
      have hs := ((mem_restrictSupport_iff _).1 hG.1) (mem_support_iff.2 h)
      simp [v957260] at hs
      exact absurd hs (by norm_num)
    rw [h0, zero_mul]
  exact hle hP

theorem w098785 {Φ Ψ : Type} (z' : Ext ι Φ Ψ → v608917 p) (P : w090445 p n ι) :
    ev (w080701.w702044 p) (fun _ => n) z' (v973109 p n P) = ev (w080701.w702044 p) (fun _ : ι => n) (fun l => z' (.inl l)) P := by
  have h : (ev (w080701.w702044 p) (fun _ => n) z').comp
      (ev (w080701.w702044 p) (fun _ : ι => n) fun l => w317477 p (fun _ : Ext ι Φ Ψ => n) (w080701.w702044 p) (.inl l)) =
      ev (w080701.w702044 p) (fun _ : ι => n) fun l => z' (.inl l) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, w505630, w588342, dif_pos v.2, w505630]
    exact w505630 z' _
  exact AlgHom.congr_fun h P

end w098176

theorem w148414 : w098176 := by
  intro p _ n k ι κ ρ z hn
  exact ⟨fun f => w098176.w720302 hn z f, fun f j hj => w098176.w143243 z f hj,
    fun hz P hP => w098176.w858543 z hz hP, fun Φ Ψ z' P => w098176.w098785 z' P⟩

end w439130.Flat
