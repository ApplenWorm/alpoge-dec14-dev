module
public import P.M56443

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc
open MvPolynomial w357961.w560388.w846893 w439130.w966260.Core

variable {p : ℕ} [Fact p.Prime]

section w726184
variable {S : Type} [CommRing S]

theorem w572502 {n : ℕ} {a b : WittVector p S} :
    w647678 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h k k.isLt
  · intro h k hk
    have := congrArg (TruncatedWittVector.coeff ⟨k, hk⟩) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] [CommRing S] in
theorem w531840 {n : ℕ} {a b : WittVector p S} (h : w647678 n a b) : w647678 n b a :=
  fun k hk => (h k hk).symm

omit [Fact p.Prime] [CommRing S] in
theorem w229340 {n : ℕ} {a b c : WittVector p S} (h₁ : w647678 n a b) (h₂ : w647678 n b c) : w647678 n a c :=
  fun k hk => (h₁ k hk).trans (h₂ k hk)

theorem w943252 {n : ℕ} {a a' c c' : WittVector p S} (ha : w647678 n a a') (hc : w647678 n c c') :
    w647678 n (a * c) (a' * c') := by
  rw [w572502] at ha hc ⊢
  rw [map_mul, map_mul, ha, hc]

theorem w970703 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S} (h : w647678 n a b) :
    w647678 n (WittVector.map f a) (WittVector.map f b) := fun k hk => by
  rw [WittVector.map_coeff, WittVector.map_coeff, h k hk]

theorem w524637 {ι : Type} (n : ℕ) (x : ι → WittVector p S) (P : MvPolynomial ι ℤ) :
    WittVector.truncate n (aeval x P) = aeval (fun l => WittVector.truncate n (x l)) P :=
  MvPolynomial.comp_aeval_apply x (WittVector.truncate n).toIntAlgHom P

theorem w781567 {ι : Type} {n : ℕ} {x x' : ι → WittVector p S} (h : ∀ l, w647678 n (x l) (x' l))
    (P : MvPolynomial ι ℤ) : w647678 n (aeval x P) (aeval x' P) := by
  have hf : (fun l => WittVector.truncate n (x l)) = fun l => WittVector.truncate n (x' l) :=
    funext fun l => w572502.mp (h l)
  rw [w572502, w524637, w524637, hf]

theorem w938948 [CharP S p] (n : ℕ) {a : WittVector p S} (ha : IsUnit (a.coeff 0)) :
    IsUnit (WittVector.truncate n a) := by
  obtain ⟨u, hu⟩ := ha
  let t : WittVector p S := WittVector.teichmuller p (↑u⁻¹ : S)
  let m : WittVector p S := 1 - a * t
  have hm0 : m.coeff 0 = 0 := by
    show WittVector.constantCoeff m = 0
    have ha0 : WittVector.constantCoeff a = ↑u := hu.symm
    have w846707 : WittVector.constantCoeff t = ↑u⁻¹ := WittVector.teichmuller_coeff_zero p _
    simp only [m, map_sub, map_one, map_mul, ha0, w846707, Units.mul_inv, sub_self]
  have hm : ∀ k, w548559.w582300.Z k (m ^ k) := by
    intro k
    induction k with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero l)
    | succ k ih =>
      rw [pow_succ]
      refine w548559.w582300.Z.mul ih fun l hl => ?_
      obtain rfl : l = 0 := by omega
      exact hm0
  have hnil : IsNilpotent (WittVector.truncate n m) := ⟨n, by
    rw [← map_pow]
    exact TruncatedWittVector.ext fun l => by
      rw [WittVector.coeff_truncate, hm n l l.isLt, TruncatedWittVector.coeff_zero]⟩
  have h1 := hnil.isUnit_one_sub
  have h2 : 1 - WittVector.truncate n m = WittVector.truncate n a * WittVector.truncate n t := by
    rw [← map_one (WittVector.truncate n), ← map_sub, ← map_mul]
    simp [m]
  rw [h2] at h1
  exact isUnit_of_mul_isUnit_left h1

theorem w575291 [CharP S p] {n : ℕ} {a c c' : WittVector p S} (ha : IsUnit (a.coeff 0))
    (h : w647678 n (a * c) (a * c')) : w647678 n c c' := by
  rw [w572502, map_mul, map_mul] at h
  exact w572502.mpr ((w938948 n ha).mul_left_cancel h)

end w726184

section Evaluation
variable {K : Type} [CommRing K] {ι : Type}

omit [Fact p.Prime] in
theorem w480998 {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] {z z' : w300491 p ι S}
    (h : ∀ l, w647678 (dep l) (z l) (z' l)) (Q : v129527 K dep) : ev K dep z Q = ev K dep z' Q := by
  have hf : (fun v : v973332 dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, hf]

theorem w122654 {dep : ι → ℕ} {S S' : Type} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (f : S →ₐ[K] S') (z : w300491 p ι S) (Q : v129527 K dep) : ev K dep (w300491.map f.toRingHom z) Q = f (ev K dep z Q) := by
  simp only [ev, w300491.map, MvPolynomial.comp_aeval_apply, WittVector.map_coeff]
  rfl

theorem w597833 {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (x : w300491 p ι S) (l : ι) :
    w647678 (dep l) (w300491.map (ev K dep x).toRingHom (w317477 p dep K) l) (x l) := by
  intro k hk
  show (WittVector.map _ (w317477 p dep K l)).coeff k = _
  rw [WittVector.map_coeff]
  have hu : (w317477 p dep K l).coeff k = X (⟨(l, k), hk⟩ : v973332 dep) := by
    show (if h : k < dep l then X (⟨(l, k), h⟩ : v973332 dep) else 0) = _
    simp only [hk, ↓reduceDIte]
  rw [hu]
  exact MvPolynomial.aeval_X _ _

theorem w812213 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : w300491 p ι S)
    (P : MvPolynomial ι ℤ) : aeval (w300491.map f z) P = WittVector.map f (aeval z P) :=
  (MvPolynomial.comp_aeval_apply z (WittVector.map f).toIntAlgHom P).symm

theorem w722706 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (x : w300491 p ι S) (P : MvPolynomial ι ℤ)
    {k : ℕ} (hk : k < n) :
    (aeval x P).coeff k = ev K (fun _ => n) x ((aeval (w317477 p (fun _ : ι => n) K) P).coeff k) := by
  have h := w781567 (fun l => w597833 (K := K) (dep := fun _ : ι => n) x l) P
  rw [← h k hk, w812213, WittVector.map_coeff]
  rfl

end Evaluation

end w439130.w966260.Loc

open MvPolynomial w357961.w560388.w846893 w439130.w966260.Core w357961.w080701 in
theorem w439130.w966260.Loc.w797221 : w439130.w966260.Loc.w802876 := by
  intro p _ σ ν ζ n D b i Q₀ R Ω _ _ j y hn hj w869464
  set U := w317477 p (fun _ : σ ⊕ ν => n) (w702044 p) with hU
  set d : v129527 (w702044 p) (fun _ : σ ⊕ ν => n) := (aeval U D).coeff 0 with w760176
  have hx0 : ∀ (S : Type) [CommRing S] [Algebra (w702044 p) S] (x : w300491 p (σ ⊕ ν) S),
      (aeval x D).coeff 0 = ev (w702044 p) (fun _ : σ ⊕ ν => n) x d :=
    fun S _ _ x => w722706 x D hn
  have w080892 : j d = (aeval (w300491.map j.toRingHom U) D).coeff 0 := by
    rw [w812213, WittVector.map_coeff]
    rfl
  by_cases w579870 : (aeval (w300491.map j.toRingHom U) D).coeff 0 = 0
  · have hd : d = 0 := hj (by rw [w080892, w579870, map_zero])
    intro S _ _ x y' hunit _
    rw [hx0, hd, map_zero] at hunit
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hunit)
    exact Subsingleton.elim _ _
  obtain ⟨hB, hC⟩ := w869464.resolve_left w579870
  have hd : d ≠ 0 := fun h => w579870 (by rw [← w080892, h, map_zero])
  have w081316 : IsUnit (j d) := IsUnit.mk0 _ (by rw [w080892]; exact w579870)
  have w462571 : ∀ s : Submonoid.powers d, IsUnit (j s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using w081316.pow k
  let j' : Localization.Away d →ₐ[w702044 p] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers d) w462571
  let w595539 : v129527 (w702044 p) (fun _ : σ ⊕ ν => n) →ₐ[w702044 p] Localization.Away d := IsScalarTower.toAlgHom (w702044 p) _ _
  have w850647 : ∀ a, j' (w595539 a) = j a := fun a => by
    simp [j', w595539, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have w337739 : Function.Injective (algebraMap (v129527 (w702044 p) (fun _ : σ ⊕ ν => n)) (Localization.Away d)) :=
    IsLocalization.injective (M := Submonoid.powers d) (S := Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have w202618 : Function.Injective j' :=
    (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := Localization.Away d)
      (g := j.toRingHom) w462571).mpr fun a c => ⟨fun h => by rw [w337739 h], fun h => by rw [hj h]⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w702044 p) Ω).injective p
  have : Nontrivial (Localization.Away d) := w337739.nontrivial
  have : CharP (Localization.Away d) p :=
    charP_of_injective_algebraMap (algebraMap (w702044 p) (Localization.Away d)).injective p
  set w226473 : w300491 p (σ ⊕ ν) (Localization.Away d) := w300491.map w595539.toRingHom U with w844436
  have hDL : IsUnit ((aeval w226473 D).coeff 0) := by
    rw [w844436, w812213, WittVector.map_coeff]
    simpa [w595539] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hY : ∀ w, ∃ w493302 : WittVector p (Localization.Away d), w647678 n (aeval w226473 D * w493302) (aeval w226473 (b w)) := by
    intro w
    obtain ⟨w493302, w638798⟩ := WittVector.truncate_surjective (p := p) (n := n) (R := Localization.Away d)
      ((w938948 n hDL).unit⁻¹ * WittVector.truncate n (aeval w226473 (b w)))
    refine ⟨w493302, w572502.mpr ?_⟩
    rw [map_mul, w638798, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  choose Y hY using hY
  have w618471 : w300491.map j'.toRingHom w226473 = w300491.map j.toRingHom U := by
    funext l
    refine WittVector.ext fun k => ?_
    simp only [w844436, w300491.map, WittVector.map_coeff]
    exact w850647 _
  have w575570 : IsUnit ((aeval (w300491.map j.toRingHom U) D).coeff 0) := IsUnit.mk0 _ w579870
  have w975388 : ∀ w, w647678 n (WittVector.map j'.toRingHom (Y w)) (y w) := by
    intro w
    refine w575291 w575570 ?_
    have h1 := w970703 j'.toRingHom (hY w)
    rw [map_mul, ← w812213, ← w812213, w618471] at h1
    rw [hB w]
    exact h1
  have E : w595539 (ev (w702044 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)
      = w595539 ((U (.inr i)).coeff 0) ^ p ^ (n - 1) * ev (w702044 p) (fun _ : ζ => n) Y R := by
    apply w202618
    have e1 : ev (w702044 p) (fun _ : σ => n) (fun l => w300491.map j.toRingHom U (.inl l)) Q₀
        = j (ev (w702044 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀) :=
      w122654 j (fun l => U (.inl l)) Q₀
    have w694113 : ev (w702044 p) (fun _ : ζ => n) y R = j' (ev (w702044 p) (fun _ : ζ => n) Y R) := by
      rw [← w122654]
      exact w480998 (fun w => w531840 (w975388 w)) R
    rw [map_mul, map_pow, w850647, w850647, ← e1, ← w694113]
    simpa only [w300491.map, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hC
  intro S _ _ x y' hunit heq
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w702044 p) S).injective p
  set φ := ev (w702044 p) (fun _ : σ ⊕ ν => n) x with hφ
  have w366310 : IsUnit (φ d) := by
    rw [← hx0 S x]
    exact hunit
  have w586910 : ∀ s : Submonoid.powers d, IsUnit (φ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hs
    simpa only [map_pow] using w366310.pow k
  let φ' : Localization.Away d →ₐ[w702044 p] S := IsLocalization.liftAlgHom (M := Submonoid.powers d) w586910
  have w301051 : ∀ a, φ' (w595539 a) = φ a := fun a => by
    simp [φ', w595539, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hUx : ∀ l, w647678 n (w300491.map φ.toRingHom U l) (x l) := fun l =>
    w597833 (K := w702044 p) (dep := fun _ : σ ⊕ ν => n) x l
  have w978870 : ∀ l, w647678 n (w300491.map φ'.toRingHom w226473 l) (x l) := by
    intro l
    have e : w300491.map φ'.toRingHom w226473 l = w300491.map φ.toRingHom U l := by
      refine WittVector.ext fun k => ?_
      simp only [w844436, w300491.map, WittVector.map_coeff]
      exact w301051 _
    rw [e]
    exact hUx l
  have w052208 : ∀ w, w647678 n (WittVector.map φ'.toRingHom (Y w)) (y' w) := by
    intro w
    refine w575291 hunit (w229340 ?_ (w531840 (heq w)))
    have h1 := w970703 φ'.toRingHom (hY w)
    rw [map_mul, ← w812213, ← w812213] at h1
    exact w229340 (w943252 (w531840 (w781567 w978870 D)) fun _ _ => rfl)
      (w229340 h1 (w781567 w978870 (b w)))
  have e1 : ev (w702044 p) (fun _ : σ => n) (fun l => x (.inl l)) Q₀
      = φ' (w595539 (ev (w702044 p) (fun _ : σ => n) (fun l => U (.inl l)) Q₀)) := by
    rw [w301051, ← w122654]
    exact w480998 (fun l => w531840 (hUx (.inl l))) Q₀
  have e2 : (x (.inr i)).coeff 0 = φ' (w595539 ((U (.inr i)).coeff 0)) := by
    rw [w301051, ← (hUx (.inr i)) 0 hn]
    simp [w300491.map, WittVector.map_coeff]
  have w694113 : ev (w702044 p) (fun _ : ζ => n) y' R = φ' (ev (w702044 p) (fun _ : ζ => n) Y R) := by
    rw [← w122654]
    exact w480998 (fun w => w531840 (w052208 w)) R
  rw [e1, e2, w694113, E, map_mul, map_pow]
