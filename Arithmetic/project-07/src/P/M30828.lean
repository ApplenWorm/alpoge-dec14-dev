module

public import P.M57185

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w954733

open Polynomial w621536 w526214

section Deriv

variable {k L : Type} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L)

def w043140 (q : L[X]) : L[X] := ∑ n ∈ Finset.range (q.natDegree + 1), monomial n (δ (q.coeff n))

theorem w658013 (q : L[X]) (n : ℕ) : (w043140 δ q).coeff n = δ (q.coeff n) := by
  rw [w043140, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), map_zero])]
  exact if_pos rfl

theorem w844308 (q : L[X]) : (w043140 δ q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [w658013, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem v201910 {E : Type} [Field E] [Algebra k E] [Algebra L E] (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = algebraMap L E (δ c)) (u : E) (hu : D u = 0) (q : L[X]) :
    D (aeval u q) = aeval u (w043140 δ q) := by
  rw [aeval_eq_sum_range, w043140, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hu, hD]
  simp [mul_comm]

end Deriv

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

theorem w810570 (j : 𝓑.v185394 ⊕ ι) (q : P.L[X]) :
    Y.pd j (aeval (Y.y 𝓑.t) q) = aeval (Y.y 𝓑.t) (w043140 (P.pd j) q) :=
  v201910 (P.pd j) (Y.pd j) (Y.w871231 j) _ (Y.w286263 j _) q

theorem w388025 (j : 𝓑.v185394 ⊕ ι) (a : Fin (𝓑.m + 1) → P.L[X]) :
    Y.pd j (v248192 𝓑 Y.y a) = v248192 𝓑 Y.y (fun l => w043140 (P.pd j) (a l)) := by
  simp only [v248192, map_sum, Derivation.leibniz, Y.w286263, w810570, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_zero, zero_add, mul_comm]

theorem w432523 (j : 𝓑.v185394 ⊕ ι) {f : Y.E} (hf : f ∈ w708171 Y) : Y.pd j f ∈ w708171 Y := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, (w388025 Y j a).symm⟩

def w461946 (𝔭 : Ideal (w708171 Y)) (w233979 : 𝔭.IsPrime) : Subalgebra P.L Y.E where
  carrier := {f | ∃ s : w708171 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ w708171 Y}
  mul_mem' := by
    rintro f g ⟨s, hs, w827350⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', w233979.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : w708171 Y) : Y.E) * (f * g) = (s * f) * (s' * g) := by push_cast; ring
    rw [e]
    exact mul_mem w827350 hsg
  add_mem' := by
    rintro f g ⟨s, hs, w827350⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', w233979.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : w708171 Y) : Y.E) * (f + g) = s' * (s * f) + s * (s' * g) := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem s'.2 w827350) (mul_mem s.2 hsg)
  algebraMap_mem' c := ⟨1, (Ideal.ne_top_iff_one _).1 w233979.ne_top, by
    simp⟩

theorem w956529 {𝔭 : Ideal (w708171 Y)} {w233979 : 𝔭.IsPrime} {f : Y.E} :
    f ∈ w461946 Y 𝔭 w233979 ↔ ∃ s : w708171 Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ w708171 Y := Iff.rfl

theorem w784135 {𝔭 : Ideal (w708171 Y)} (w233979 : 𝔭.IsPrime) {f : Y.E} (hf : f ∈ w708171 Y) :
    f ∈ w461946 Y 𝔭 w233979 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 w233979.ne_top, by simpa using hf⟩

theorem w505615 (j : 𝓑.v185394 ⊕ ι) {𝔭 : Ideal (w708171 Y)} (w233979 : 𝔭.IsPrime) {f : Y.E}
    (hf : f ∈ w461946 Y 𝔭 w233979) : Y.pd j f ∈ w461946 Y 𝔭 w233979 := by
  obtain ⟨s, hs, w827350⟩ := hf
  refine ⟨s * s, w233979.mul_notMem hs hs, ?_⟩
  have e : ((s * s : w708171 Y) : Y.E) * Y.pd j f =
      s * Y.pd j (s * f) - Y.pd j (s : Y.E) * (s * f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (w432523 Y j w827350)) (mul_mem (w432523 Y j s.2) w827350)

theorem w883771 {f : Y.E}
    (h : ∀ (𝔪 : Ideal (w708171 Y)) (w944744 : 𝔪.IsMaximal), f ∈ w461946 Y 𝔪 w944744.isPrime) : f ∈ w708171 Y := by
  let I : Ideal (w708171 Y) :=
    { carrier := {s | (s : Y.E) * f ∈ w708171 Y}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : w708171 Y) : Y.E) * f ∈ w708171 Y
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change ((0 : w708171 Y) : Y.E) * f ∈ w708171 Y; simp
      smul_mem' := fun c {a} ha => by
        change ((c * a : w708171 Y) : Y.E) * f ∈ w708171 Y
        push_cast; rw [mul_assoc]; exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have : (1 : w708171 Y) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, w827350⟩ := h M hM
    exact absurd (hIM w827350) hs

theorem w061478 {p q : 𝓑.v185394 ⊕ ι} (h : p ≠ q) : P.x p 𝓑.t ≠ P.x q 𝓑.t := by
  intro he
  have h1 : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s u w905690
    by_cases hu : u = 0
    · subst hu
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at w905690
      exact ⟨w905690, rfl⟩
    · refine absurd ?_ 𝓑.transcendental
      have : 𝓑.t = algebraMap k K (-(s / u)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at w905690
        rw [map_neg, map_div₀, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ ((_root_.map_ne_zero _).2 hu),
          mul_comm, w905690, zero_div]
      rw [this]
      exact isAlgebraic_algebraMap _
  have hli := P.independent p 2 _ h1
  have hmem : P.x p 𝓑.t ∈ P.v121055 ({p}ᶜ : Set (𝓑.v185394 ⊕ ι)) := he ▸
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 (Ne.symm h)) ⟨_, rfl⟩)
  have hc : (P.x p ∘ ![(1 : K), 𝓑.t]) = ![P.x p 1, P.x p 𝓑.t] := by
    ext i; fin_cases i <;> rfl
  rw [hc, LinearIndependent.pair_iff] at hli
  have := (hli ⟨_, hmem⟩ (-1) (by
    change P.x p 𝓑.t * P.x p 1 + (-1 : P.L) * P.x p 𝓑.t = 0
    rw [map_one]; ring)).2
  exact absurd (congrArg Subtype.val this) (by simp)

theorem w615306 (p : 𝓑.v185394 ⊕ ι) : Y.v901826 p = aeval (Y.y 𝓑.t) (X - C (P.x p 𝓑.t)) := by
  simp [v938478.v901826]

theorem w486123 (p : 𝓑.v185394 ⊕ ι) : Y.v901826 p ∈ w708171 Y := w615306 Y p ▸ w713358 Y _

theorem w680007 (p q : 𝓑.v185394 ⊕ ι) : v080867 Y q ⟨_, w486123 Y p⟩ = P.x q 𝓑.t - P.x p 𝓑.t := by
  have e : (⟨Y.v901826 p, w486123 Y p⟩ : w708171 Y) = ⟨_, w713358 Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (w615306 Y p)
  rw [e, v080867, w873779]
  simp

def w842437 (p : 𝓑.v185394 ⊕ ι) : Ideal (w708171 Y) := RingHom.ker (v080867 Y p)

theorem w105492 (p : 𝓑.v185394 ⊕ ι) : (w842437 Y p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap P.L _ c, by simp⟩

theorem w392165 {p : 𝓑.v185394 ⊕ ι} {b : w708171 Y} : b ∈ w842437 Y p ↔ v080867 Y p b = 0 :=
  RingHom.mem_ker

theorem w651849 : Function.Injective (w842437 Y) := by
  intro p q hpq
  by_contra h
  have hp : (⟨_, w486123 Y p⟩ : w708171 Y) ∈ w842437 Y p := by
    rw [w392165, w680007, sub_self]
  rw [hpq, w392165, w680007, sub_eq_zero] at hp
  exact w061478 (Ne.symm h) hp

theorem w182032 {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A]
    (φ : K →ₐ[k] A) (r : P.L[X]) (a : Fin (𝓑.m + 1) → P.L[X]) :
    v248192 𝓑 φ (fun l => r * a l) = aeval (φ 𝓑.t) r * v248192 𝓑 φ a := by
  simp [v248192, Finset.mul_sum, mul_assoc]

def w310061 (p : 𝓑.v185394 ⊕ ι) : Y.E := v248192 𝓑 Y.y (fun l => C (P.x p (𝓑.dual l)))

theorem w476055 (p : 𝓑.v185394 ⊕ ι) : w310061 Y p ∈ w708171 Y := ⟨_, rfl⟩

theorem w937771 (p : 𝓑.v185394 ⊕ ι) : Y.kernel p = w310061 Y p / Y.v901826 p := by
  simp [v938478.kernel, w310061, v248192, Algebra.smul_def]

theorem w763839 (p : 𝓑.v185394 ⊕ ι) : v080867 Y p ⟨_, w476055 Y p⟩ = 1 := by
  refine (w762928 Y (P.x p) (fun l => C (P.x p (𝓑.dual l))) (w476055 Y p)).trans ?_
  rw [v248192]
  simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, ← map_sum]
  rw [← map_one (P.x p), ← w809707 𝓑]
  simp only [map_sum, map_mul, mul_comm]

theorem w372176 (p : 𝓑.v185394 ⊕ ι) (b : w708171 Y) : ∃ c ∈ w708171 Y,
    (b : Y.E) * w310061 Y p - algebraMap P.L Y.E (v080867 Y p b) * w310061 Y p = Y.v901826 p * c := by
  set a := v812463 Y b
  set E : Fin (𝓑.m + 1) → P.L[X] := fun l => C (P.x p (𝓑.dual l))
  set v := v080867 Y p b
  have w573381 : v = v248192 𝓑 (P.x p) a := rfl
  set δ : Fin (𝓑.m + 1) → P.L[X] := w438611 𝓑 a E - fun l => C v * E l
  have w432456 : ∀ c, (δ c).IsRoot (P.x p 𝓑.t) := by
    intro c
    have ht : ∀ q : k[X], eval (P.x p 𝓑.t) (q.map (algebraMap k P.L)) = P.x p (aeval 𝓑.t q) := fun q => by
      rw [v259204 𝓑 (L := P.L) (P.x p) q, coe_aeval_eq_eval]
    simp only [IsRoot, δ, Pi.sub_apply, eval_sub, eval_mul, eval_C, w438611, eval_finset_sum, E, w573381, v248192,
      coe_aeval_eq_eval, ht]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, w392785, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  refine ⟨v248192 𝓑 Y.y (fun c => δ c /ₘ (X - C (P.x p 𝓑.t))), ⟨_, rfl⟩, ?_⟩
  rw [w615306, ← w182032]
  simp_rw [mul_divByMonic_eq_iff_isRoot.2 (w432456 _)]
  rw [show δ = w438611 𝓑 a E - fun l => C v * E l from rfl, w004155, ← w314262, w999788,
    show v248192 𝓑 Y.y a = b from w550489 Y b]
  rfl

end w954733
end w387988.w897473
