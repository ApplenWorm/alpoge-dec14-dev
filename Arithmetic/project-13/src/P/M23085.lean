import P.M10357
import P.M44118
import P.M14500
import Q.M31110
import Q.M18194

section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334)

namespace v349639

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (κ : v943885 Φ B s)

end Tower

section Weight
variable (p : ℕ)

def w724118 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) : ℤ :=
  Finsupp.weight (fun v : v973332 dep => (p : ℤ) ^ v.1.2) a

theorem w185139 {ι : Type} {dep : ι → ℕ} (a b : v174850 dep) :
    w724118 p (a + b) = w724118 p a + w724118 p b := map_add _ _ _

theorem w069780 {ι : Type} {dep : ι → ℕ} : w724118 p (0 : v174850 dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem w615456 {ι : Type} (n : ℕ) (a : v174850 fun _ : ι => n) :
    v957260 p 1 a * (p : ℝ) ^ n = p * (w724118 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, w724118, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, w269440]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem w017895 {ι : Type} {n : ℕ} (hn : 0 < n) (a : v174850 fun _ : ι => n) (k : ℝ) :
    v957260 p 1 a ≤ k ↔ (w724118 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := w615456 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (w724118 p a : ℝ) = v957260 p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem w256534 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  classical
  rw [w606670]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def w587861 (x : ℤ) : AddSubgroup (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ w271546 p _ K 1 (N * v957260 p 1 J) ∧
    (x < w724118 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem w430586 {h : v129527 K fun _ : Φ => n} (hh : h ∈ w271546 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ w587861 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with w513829
  · rw [coeff_C]
    split_ifs with ha
    · subst w513829 ha
      refine ⟨by simpa [v957260] using hh, fun h => ?_⟩
      rw [w069780] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem w305349 {P : v129527 (v129527 K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ w271546 p _ K 1 (N * v957260 p 1 J)) :
    (MvPolynomial.map C P : v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ w587861 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [w069780]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem w130398 (v : v973332 fun _ : ι => n) :
    (C (X v) : v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ w587861 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with w513829
  · subst w513829
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [v957260] using w256534 p (1 : K),
        fun h => absurd h (by subst ha; simp [w724118, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def w576041 : w548559.w560912 (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := w587861 p n N
  one := by simpa using w430586 (ι := ι) (κ := κ) (N := N) (w256534 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have w513829 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := w294710 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← w763942, w513829] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, w185139] at h
      rcases lt_or_ge x (w724118 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem w909709 : Monotone (w576041 (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem w513544 (c : K) :
    algebraMap K (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (w576041 p n N).F 0 := by
  have : algebraMap K (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact w430586 (w256534 p c) le_rfl

theorem w821464 {S : Type} [CommRing S] (Ψ : w548559.w560912 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)
  (κ : v943885 Φ B s) (n : ℕ)

end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : v827334 γ s Φ B) (κ : v943885 Φ B s)

end Clear

end v349639
end w439130.V.v621234

end

end

section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334 w647678)

namespace w047766
open v349639

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)

theorem w895456 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : w884527 𝓜 c T Θ v) :
    w884527 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, w021680 (fun g => f (c g)) (fun i => f (T i)) P = f (w021680 c T P) := fun P => by
    rw [w021680, w021680, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, w930919 (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (w930919 c T Θ a) :=
      fun a => by
    rw [w930919, w930919, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem w843271 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : w094771 I c) : w094771 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem w717205 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : v129527 K dep) :
    ev K dep (w317477 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (w317477 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [w695311, w711854.w995281 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem w850502 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : w300491 p ι S)
    (Q : v129527 K dep) : ev K dep (w300491.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (w968919 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def w363190 : Ideal (v129527 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ v957260 p 1 J})

abbrev w343906 : Type := v129527 S (fun _ : Fin s => n) ⧸ w363190 p S s n t

def w511317 : w300491 p (Fin s) (w343906 p S s n t) := w300491.map (Ideal.Quotient.mk _) (w317477 p _ S)

def w584929 : WittVector p S →+* WittVector p (w343906 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem w970789 {K : Type} [CommRing K] [Algebra K S] (Q : v129527 K fun _ : Fin s => n) :
    ev K _ (w511317 p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← w717205 p]
  exact (w968919 (Ideal.Quotient.mkₐ K (w363190 p S s n t)) (w317477 p _ S) Q).symm

theorem v642294 (x : S) : Ideal.Quotient.mk (w363190 p S s n t) (C x) =
    algebraMap S (w343906 p S s n t) x := rfl

theorem w485408 {P P' : v129527 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (w363190 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : v174850 fun _ : Fin s => n}
    (w513829 : v957260 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, w363190, mem_ideal_span_monomial_image] at h
  by_contra w713276
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 w713276)
  have : v957260 p 1 J' ≤ v957260 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, w763942]
    exact le_add_of_nonneg_right (w073840 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ v957260 p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : v943885 Φ B s)

def w834502 {A : Type} [CommRing A] [Algebra K A]
    (ρ : w300491 p Φ (v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : w300491 p Φ A) (ε : w300491 p (Fin s) A) : w300491 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : v973332 (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end w047766

end w439130.V.v621234

end

end
