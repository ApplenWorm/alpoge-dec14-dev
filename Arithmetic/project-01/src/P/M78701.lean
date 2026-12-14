import P.M08415

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w458571 MvPolynomial

namespace w994296

variable {p : ℕ} [Fact p.Prime]

theorem w899177 {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    w474281 p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem w984448 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : v174850 (w088082 dep) →₀ E} {f : A →ₐ[K] E} {n : v973332 dep → ℕ → A} {M : ℕ}
    (h : ∀ x : w300491 p (v973332 dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (w474281 p i (x β))) (n β i)))
    (z : v973332 dep → ℤ) :
    val t (w664217 p K z) = f (∏ β, ∏ i ∈ Finset.range M, w360443 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [w664217, w899177, map_intCast]

theorem w609950 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : w300491 p ι K) :
    aeval (fun β : v973332 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (v908241 dep c K y) =
      ∏ β : v973332 dep, w360443 c (dep β.1.1)
        (WittVector.map (algebraMap K A) (w474281 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [v908241, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, w401133, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end w994296

open w994296 in
theorem w238553 (h1 : w644234) (h2 : w793205) (h3 : w189373) (h4 : w103597) (h5 : w794513) :
    w994296 := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht w469651
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, w107972⟩ := ht.v343950
  obtain ⟨n, M, h, hM, w255170⟩ := h1 p dep c K A E D t ht f T hc w469651 hf hT hcoeff w107972
  obtain ⟨M', ν, g⟩ := h.w510091 hc
  refine ⟨_, _, w172881 hc h g hM (w984448 w255170), fun x y hxy => ?_⟩
  have hR : w038336 fun u w : v973332 dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, w068427 c D n β (x β)), (w416869 ht).1 ?_, ?_⟩
  · have := (w002935 ht f).v459462 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => w068427 c D n β (x β)) fun β _ => (w002935 ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (w002935 ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : v973332 dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, w609950, w255170, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (w002935 ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (w002935 ht f) D n h hc y x hxy, ← map_sub]
    exact (w416869 ht).1 (h5 p dep c K A (w002935 ht f) D n M' ν g h hc y)

end w439130.w906888.w731238.w853034
