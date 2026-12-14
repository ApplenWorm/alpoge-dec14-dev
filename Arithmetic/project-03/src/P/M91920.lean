module
public import P.M36938
public import P.M23187
public import P.M24649

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w125629

open MvPolynomial w439130.w611278 w439130.w056416 Matrix Complex

variable {g M : ℕ}

theorem w418931 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w533175 {σ A : Type} [CommRing A] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w d) (κ : A) (x : σ → A) :
    aeval (fun l => κ ^ w l * x l) P = κ ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, w i * m i = d := by
    rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hw]
  ring

private theorem w505361 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : w999892 U}
    (h : ∀ x, w999892.v080867 x F = w999892.v080867 x G) : F = G :=
  Subtype.ext (funext h)

def w717591 (R : w935068 g M → w246527 g M → w246527 g M → w935068 g M →
    MvPolynomial (Option (w935068 g M)) ℤ) (a : w935068 g M) (e e' : w246527 g M)
    (c : w935068 g M) : w660187 g :=
  aeval (fun o : Option (w935068 g M) => o.elim (algebraMap ℂ (w660187 g) (w794249 M)) (w941724 0 M))
    (R a e e' c)

theorem w034502 {s : ℕ} {R : w935068 g M → w246527 g M → w246527 g M →
    w935068 g M → MvPolynomial (Option (w935068 g M)) ℤ} (hR : w631448 s R)
    (a : w935068 g M) (e e' : w246527 g M) :
    ∑ c, w717591 R a e e' c * w941724 0 M c = 0 ∧
      ∀ j k, (2 : w660187 g) ^ g * w941724 0 M a ^ 2 *
        (w941724 {j} M e.1 * w941724 {k} M e'.1 + w941724 {k} M e.1 * w941724 {j} M e'.1) =
          ∑ c, w717591 R a e e' c * w941724 {j, k} M c := by
  let w218055 : w935068 g M → w034115 g := fun c =>
    aeval (fun o : Option (w935068 g M) => o.elim (algebraMap ℂ (w034115 g) (w794249 M)) (w616038 0 M))
      (R a e e' c)
  have hρ : ∀ c, w717591 R a e e' c = w837711 g (w218055 c) := by
    intro c
    rw [w717591, show w837711 g (w218055 c) = (w837711 g).toRingHom (w218055 c) from rfl]
    dsimp only [w218055]
    erw [w418931]
    congr 2
    funext o
    cases o with
    | none => exact ((w837711 g).commutes _).symm
    | some b => rfl
  have w107972 : ∀ (x : w144373 g) c, w999892.v080867 x (w218055 c) =
      aeval (fun o : Option (w935068 g M) => o.elim (w794249 M) (w667951 M (w144437 x.1)))
        (R a e e' c) := by
    intro x c
    rw [show w999892.v080867 x (w218055 c) = (w999892.v080867 x).toRingHom (w218055 c) from rfl]
    dsimp only [w218055]
    erw [w418931]
    congr 2
    funext o
    cases o with
    | none => exact (w999892.v080867 x).commutes _
    | some b =>
      show w970752 0 M (w144437 x.1) 0 b = w667951 M (w144437 x.1) b
      rw [w667951, w639509]
  have w532567 : ∀ (x : w144373 g) (s' : Multiset (Fin g)) (b : w935068 g M),
      w999892.v080867 x (w616038 s' M b) = w970752 s' M (w144437 x.1) 0 b := fun _ _ _ => rfl
  obtain ⟨-, H⟩ := hR a e e'
  constructor
  · have key : ∑ c, w218055 c * w616038 0 M c = 0 := by
      refine w505361 fun x => ?_
      simp only [map_sum, map_mul, map_zero, w107972, w532567]
      have h := (H _ x.2).1
      simp only [w667951, w639509] at h ⊢
      exact h
    have := congrArg (w837711 g) key
    simp only [map_sum, map_mul, map_zero] at this
    simp only [hρ]
    exact this
  · intro j k
    have key : (2 : w034115 g) ^ g * w616038 0 M a ^ 2 *
        (w616038 {j} M e.1 * w616038 {k} M e'.1 + w616038 {k} M e.1 * w616038 {j} M e'.1) =
          ∑ c, w218055 c * w616038 {j, k} M c := by
      refine w505361 fun x => ?_
      simp only [map_sum, map_mul, map_add, map_pow, map_ofNat, w107972, w532567]
      have h := (H _ x.2).2 j k
      simp only [w667951, w639509, v049955] at h ⊢
      exact h
    have := congrArg (w837711 g) key
    simp only [map_sum, map_mul, map_add, map_pow, map_ofNat] at this
    simp only [hρ]
    exact this

theorem w949301 {s : ℕ} {R : w935068 g M → w246527 g M →
    w246527 g M → w935068 g M → MvPolynomial (Option (w935068 g M)) ℤ}
    (hR : w631448 s R) (a : w935068 g M) (e e' : w246527 g M) :
    ((2 : w660187 g) ^ g * w837711 g (w252331 M a) ^ 2) • (w652560 g • w622018 M e.1 e'.1) =
      ∑ c, aeval (fun o : Option (w935068 g M) => o.elim (algebraMap ℂ (w660187 g) (w794249 M))
        fun b => w837711 g (w252331 M b)) (R a e e' c) • w053052 M c := by
  obtain ⟨H0, H2⟩ := w034502 hR a e e'
  have hhom : ∀ c, aeval (fun o : Option (w935068 g M) => o.elim (algebraMap ℂ (w660187 g) (w794249 M))
      fun b => w837711 g (w252331 M b)) (R a e e' c) = w652560 g ^ 3 * w717591 R a e e' c := by
    intro c
    rw [w717591, ← w533175 ((hR a e e').1 c).2]
    congr 2
    funext o
    cases o with
    | none => simp
    | some b => simp [w284426]
  simp only [hhom]
  simp only [w284426]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [w622018, Option.elim_none, mul_zero, w075538]
    have h' : ∑ c, w652560 g ^ 3 * w717591 R a e e' c * w941724 0 M c = 0 := by
      rw [← mul_zero (w652560 g ^ 3), ← H0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h', mul_zero]
  | some p =>
    simp only [w622018, Option.elim_some, w596510]
    have := congrArg (w652560 g ^ 4 * w198085 g * ·) (H2 p.1.1 p.1.2)
    simp only [Finset.mul_sum] at this
    convert this using 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end w439130.w611278.w960669.w125629
