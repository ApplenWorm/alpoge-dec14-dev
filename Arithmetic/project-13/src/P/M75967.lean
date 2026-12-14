import P.M19410
import P.M67784
import P.M93537

section

noncomputable section
namespace w439130.V.v748001
open w357961 w357961.w560388.w846893 Polynomial

variable {γ ι : Type}

theorem w629416 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (w021680 c x) = w021680 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [w021680]) fun i => by cases i <;> simp [w021680]

theorem w807605 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : w094771 I c) : w094771 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) :=
      fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem w990404 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω]
    [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : w300491 p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x))
    {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (w021680 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → v129527 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* v129527 K fun _ : ι => n := w021680 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : v129527 K (fun _ : ι => n) →ₐ[K] Polynomial (v129527 K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : v129527 K (fun _ : ι => n) →+* Polynomial (v129527 K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w021680]) fun i => ?_
    rcases i with g | l
    · simp [h, w021680, φ]
    · have w713276 : (⟨(e l, 0), hn⟩ : v973332 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : v973332 fun _ : ι => n => w.1.1) h')
      simp only [h, w021680, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg w713276)
  have hQ : (φ : v129527 K (fun _ : ι => n) →+* Polynomial (v129527 K fun _ : ι => n)) (W.eval₂ h (v θ)) =
      W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : v129527 K (fun _ : ι => n) →+* Polynomial (v129527 K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have w713276 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have w000881 : (ev K (fun _ : ι => n) x : v129527 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (w021680 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w021680]) fun i => ?_
      rcases i with g | l
      · simp [h, w021680, ev]
      · simp only [h, w021680, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← w000881]
  exact (map_ne_zero_iff _ hx).2 w713276

def w665753 {ζ : Type} (n : ℕ) (v : v973332 fun _ : ζ => n) : v973332 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem w758244 {ζ : Type} (n : ℕ) : Function.Injective (w665753 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [w665753, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem w859594 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : v129527 K fun _ : ζ => n} (hR : R ∈ w271546 p _ K 1 k) :
        MvPolynomial.rename (w665753 n) R ∈ w271546 p _ K 1 k := by
  classical
  refine w606670.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (w758244 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (w606670.1 hR a ha)
  rw [v957260, v957260, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (w758244 n)]
  rfl

theorem w267614 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem w400562 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n)
    (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : v129527 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ w271546 p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : v129527 K fun _ : ζ => n) ∈ w271546 p _ K 1
      ((p : ℝ) / (p : ℝ) ^ n) := by
    refine w606670.2 fun a ha => le_of_eq ?_
    rw [w423200.1 (w360855.w143506 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [w269440]
  have := w539713 h1 (p ^ (n - 1))
  rwa [w267614 p hn] at this

theorem w058872 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (w512847 : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← w512847 j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem w422277 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (v668546 ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (v668546 ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (v668546 ε i) = _
    rw [v668546, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
        ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end w439130.V.v748001

end

end

section

noncomputable section
namespace w439130.V.v748001
open w357961 w439130.V Polynomial NumberField

theorem w148878 {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']

theorem w750178 {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : w754724 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, w148878]
  have h0 : v668546 ε 0 = 1 := by
    rw [v668546, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, v668546 ε i.succ = 0 := fun i => by
    simp [v668546, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem w038942 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem w050175 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

end w439130.V.v748001

end

end

section

noncomputable section
namespace w439130.V.v748001
open Polynomial

namespace w156565

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem w778340 (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem w223989 [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := w439130.w761056.v452909 p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), w439130.w761056.w107084]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, w047094⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, w778340, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [w778340, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map];
          exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 w047094
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end w156565

theorem w759709 : w156565 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have w642418 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree,
      w642418]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have w432456 : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine w156565.w223989 W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω))
        (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ w423507 using w432456
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [w423507] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have w344578 : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map w344578 Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have w117508 : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW w117508]
  rw [← heq, Multiset.map_map]
  rfl

end w439130.V.v748001

end

end
