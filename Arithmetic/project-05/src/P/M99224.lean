module
public import P.M43053

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open MvPolynomial w439130.w966260.Core

variable {ι : Type}

theorem w300092 (d : Option ι →₀ ℕ) :
    (d.sum fun _ n => n) = d none + d.some.sum fun _ n => n :=
  Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl

theorem w376907 (a : ι →₀ ℕ) : a.degree = a.sum fun _ n => n := rfl

theorem w785100 {S : Type} [CommMonoid S] (a : ι →₀ ℕ) (c : S) (t : ι → S) :
    (a.prod fun l n => (c * t l) ^ n) = c ^ (a.sum fun _ n => n) * a.prod fun l n => t l ^ n := by
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem w219068 {S : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (d : Option ι →₀ ℕ) (c : ℤ) :
    aeval x (monomial d c) = x none ^ (d.sum fun _ n => n) * aeval t (monomial d.some c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), w300092]
  simp only [hx, w785100]
  ring

theorem w871620 {S α : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (k : ℕ) (s : Finset α) (e : α → Option ι →₀ ℕ) (c : α → ℤ)
    (he : ∀ a ∈ s, ((e a).sum fun _ n => n) = k) :
    aeval x (∑ a ∈ s, monomial (e a) (c a)) =
      x none ^ k * aeval t (∑ a ∈ s, monomial (e a).some (c a)) := by
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [w219068 x t hx, he a ha]

theorem w888992 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (c : α → ℤ) {k : ℕ}
    (h : ∀ a ∈ s, ((e a).sum fun _ n => n) ≤ k) : (∑ a ∈ s, monomial (e a) (c a)).totalDegree ≤ k :=
  (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (h a ha))

theorem w952180 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (he : Set.InjOn e s)
    (c : α → ℤ) {a : α} (ha : a ∈ s) : (∑ b ∈ s, monomial (e b) (c b)).coeff (e a) = c a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b hb w713276
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (he (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) h) w713276
  · exact fun h => absurd ha h

theorem w925872 {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ}
    (he : Set.InjOn e s) (c : α → ℤ) (d : σ →₀ ℕ) :
    (∑ b ∈ s, monomial (e b) (c b)).coeff d = 0 ∨
      ∃ a, (∑ b ∈ s, monomial (e b) (c b)).coeff d = c a := by
  classical
  by_cases h : ∃ a ∈ s, e a = d
  · obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a, w952180 he c ha⟩
  · refine Or.inl ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd ⟨b, hb, h'⟩ h

def w751275 (k : ℕ) (a : ι →₀ ℕ) : Option ι →₀ ℕ :=
  a.mapDomain some + Finsupp.single none (k - a.degree)

theorem w891602 (k : ℕ) (F : MvPolynomial ι ℤ) :
    hom k F = ∑ a ∈ F.support, monomial (w751275 k a) (F.coeff a) := rfl

theorem w795585 (k : ℕ) (a : ι →₀ ℕ) : (w751275 k a).some = a := by
  ext l
  simp [w751275, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

theorem w018573 (k : ℕ) (a : ι →₀ ℕ) : w751275 k a none = k - a.degree := by
  rw [w751275, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

theorem w189298 (k : ℕ) : Function.Injective (w751275 (ι := ι) k) := fun a b h => by
  rw [← w795585 k a, h, w795585]

theorem w532559 (k : ℕ) {a : ι →₀ ℕ} (ha : (a.sum fun _ n => n) ≤ k) :
    ((w751275 k a).sum fun _ n => n) = k := by
  rw [w300092, w018573, w795585, w376907]
  omega

theorem w727610 {σ : Type} {H : MvPolynomial σ ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {d : σ →₀ ℕ} (hd : d ∈ H.support) : (d.sum fun _ n => n) = k := by
  have h := hH (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

theorem w761952 {H : MvPolynomial (Option ι) ℤ} {k : ℕ} (hH : H.IsHomogeneous k) :
    Set.InjOn (fun d : Option ι →₀ ℕ => d.some) (H.support : Set (Option ι →₀ ℕ)) := by
  intro d hd d' hd' h
  dsimp only at h
  have e₁ := w727610 hH (Finset.mem_coe.1 hd)
  have e₂ := w727610 hH (Finset.mem_coe.1 hd')
  rw [w300092, h] at e₁
  rw [w300092] at e₂
  ext o
  cases o with
  | none => omega
  | some l => simpa using DFunLike.congr_fun h l

def w754557 (H : MvPolynomial (Option ι) ℤ) : MvPolynomial ι ℤ :=
  ∑ d ∈ H.support, monomial d.some (H.coeff d)

theorem w432439 {σ : Type} (x : σ → ℤ) (H : MvPolynomial σ ℤ) :
    aeval (fun o => (x o : ℚ)) H = ((eval x H : ℤ) : ℚ) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w985709 : w409182 := by
  intro ι k
  refine ⟨fun F hF => ⟨?_, fun d => ?_, fun S _ x t hx => ?_⟩, ?_⟩
  · rw [w891602]
    exact w888992 _ fun a ha => (w532559 k ((le_totalDegree ha).trans hF)).le
  · rw [w891602]
    rcases w925872 (e := w751275 k) (fun _ _ _ _ h => w189298 k h)
      (fun a => F.coeff a) d with h | ⟨a, h⟩
    exacts [Or.inl h, Or.inr ⟨a, h⟩]
  · rw [w891602, w871620 x t hx k F.support (w751275 k) (fun a => F.coeff a)
      fun a ha => w532559 k ((le_totalDegree ha).trans hF)]
    simp only [w795585]
    conv_rhs => rw [F.as_sum]
  · intro H x t m J w513829 w152520 w725063 w214884 hx0 hx w000881
    obtain ⟨w795580, hcoeff⟩ := w214884
    have hinj := w761952 w725063
    unfold w439130.w966260.Core.v667774 v665907
    refine ⟨w754557 H, ?_, ⟨?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨d, hd⟩ := ne_zero_iff.1 w152520
      rw [ne_zero_iff]
      refine ⟨d.some, ?_⟩
      rwa [show (w754557 H).coeff d.some = H.coeff d from
        w952180 hinj (fun d => H.coeff d) (mem_support_iff.2 hd)]
    · refine w888992 _ fun d hd => ?_
      have h := w727610 w725063 hd
      rw [w300092] at h
      omega
    · rcases (show (w754557 H).coeff a = 0 ∨ ∃ d, (w754557 H).coeff a = H.coeff d from
        w925872 hinj (fun d => H.coeff d) a) with h | ⟨d, h⟩
      · rw [h]
        simp [v023688, w513829]
      · rw [h]
        exact hcoeff d
    · have key := w871620 (fun o => (x o : ℚ)) t hx k H.support (fun d => d)
        (fun d => H.coeff d) fun d hd => w727610 w725063 hd
      rw [← H.as_sum, w432439, w000881, Int.cast_zero] at key
      have w961844 : ((x none : ℤ) : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hx0)
      exact (mul_eq_zero.1 key.symm).resolve_left w961844

end w439130.w966260.w249689
