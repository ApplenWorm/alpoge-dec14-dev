import P.M16658

set_option autoImplicit false
noncomputable section
namespace w675311.K.w908027
open IntermediateField w955610 w803620 GT Set w740347.w196953.J w259781 w259781.w088164 Classical
open Fintype (card)
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R] {n q : ℕ}
theorem w284799 [CharZero Ω] (w824676 : w999701) (w840570 : w931621) {z : Fin n → R} {D : Fin n → Derivation Ω R R} (w357546 : w387038 z D) {O : ValuationSubring R} (o : w927134 Ω O) {m a : ℕ} (m0 : 0 < m) (am : a ≤ m) {g : R}
    (h : ∀ π, w369767 O π → w588642 D O m (g * π ^ (m - a)) 1) : ∃ (π : R) (u : Fin n → R), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g / π ^ a) ≤ O.valuation ((w707046 D u / ∏ j, u j) ^ m) := by
  rcases w824676 Ω R w357546.fg _ z D w357546 O o with d | ⟨u, i, d, un⟩
  · have := o.1
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨β, -, w564077, e⟩ := w549013 (fun _ : Unit => g / π ^ a) O
    obtain ⟨u, hu, l⟩ := d β
    rw [one_mul, pow_one, e] at l
    have l1 := (w017923 _ O).trans l
    have u0 : ∏ j, u j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ z => by
      rw [w707046, Matrix.det_eq_zero_of_column_eq_zero j fun i => by simp [z]] at l1
      simp at l1
    have w079641 : O.valuation (w707046 D u) ≤ O.valuation (w707046 D u / ∏ j, u j) := by
      rw [map_div₀, le_div_iff₀ (O.valuation.pos_iff.2 u0)]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun j _ => hu j))
    refine ⟨π, u, by simpa using hπ.ne_zero, (O.valuation_lt_one_iff π).1 hπ.not_isUnit, ((w647261 (fun _ : Unit => g / π ^ a) O ()).trans (l.trans w079641)).trans ?_⟩
    rw [map_pow]
    exact le_self_pow₀ (l1.trans w079641) m0.ne'
  · have l := ((w840570 Ω R w357546.fg _ z D w357546 O o).2.1 u i m _ 1 d un).1 (h _ un)
    have e : O.valuation (∏ j, u j) = O.valuation (u i) := by
      rw [map_prod, Finset.prod_eq_single i (fun j _ n => by simpa using d.2.2 (.X j) (MvPolynomial.X_ne_zero j) (by simpa using n.symm)) (by simp)]
    refine ⟨u i, u, un.1, un.2.1, ?_⟩
    rw [map_pow, map_div₀ _ (w707046 D u), e, div_pow, le_div_iff₀ (pow_pos (O.valuation.pos_iff.2 un.1) m), ← map_pow, ← map_mul]
    rw [one_mul] at l
    convert l using 2
    rw [pow_sub₀ _ un.1 am]; ring
variable (Ω) in
def v885041 (y : Fin q → R) (μ : ValuationSubring R → ℕ) : w236054 Ω R := fun _ L _ _ e O => if ∀ i j, e i (y j) ∈ O then 1 else
  sInf {c | c ≠ 0 ∧ ∃ i, w927134 Ω (O.comap (e i : R →+* L)) ∧ (¬ ∀ j, e i (y j) ∈ O) ∧ μ (O.comap (e i : R →+* L)) = c}
variable {y : Fin q → R} {μ : ValuationSubring R → ℕ}
theorem w688735 (h : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (O : ValuationSubring R) (o : w927134 Ω O) : (v885041 Ω y μ).v122109 O = μ O := by
  by_cases a : ∀ j, y j ∈ O
  · rw [h O a]; exact if_pos fun _ => a
  refine (if_neg fun b => a (b ())).trans ?_
  change sInf {c | c ≠ 0 ∧ ∃ _ : Unit, w927134 Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = _
  by_cases z : μ O = 0
  · rw [z, Nat.sInf_eq_zero]
    exact .inr (eq_empty_of_forall_notMem fun c ⟨c0, _, _, _, e⟩ => c0 e.symm)
  · rw [show {c | c ≠ 0 ∧ ∃ _ : Unit, w927134 Ω O ∧ (¬ ∀ j, y j ∈ O) ∧ μ O = c} = {μ O} from
      subset_antisymm (fun c ⟨_, _, _, _, e⟩ => e.symm) (by rintro _ rfl; exact ⟨z, (), o, a, rfl⟩), csInf_singleton]
theorem v187697 (O : ValuationSubring R) : w932892 {none} O.valuation (Option.elim · 1 y) ↔ ∀ j, y j ∈ O := by
  simp [w932892, Option.forall, O.valuation_le_one_iff]
theorem v956908 (w200640 : w307827) (w676138 : w846000) (w824676 : w999701) (w102785 : w866873) (w840570 : w931621) (w706332 : w015025) [Algebra w848704.w687479 Ω] [Algebra w848704.w687479 R] [IsScalarTower w848704.w687479 Ω R] {d : ℕ} {t : Fin d → Ω} {z : Fin n → R}
    {D : Fin n → Derivation Ω R R} (tb : IsTranscendenceBasis w848704.w687479 t) (co : w387038 z D) (h1 : ∀ O, (∀ i, y i ∈ O) → μ O = 1) (w774495 : w269095 D μ) : w911996 w848704.w687479 (v885041 Ω y μ) t z D := by
  have := w684624 w848704.w687479 Ω
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ⟨q, y, fun O _ h => if_pos fun _ => h⟩, fun l x => ?_, fun m m0 r g hg => ?_⟩
  · refine @if_congr ℕ _ _ (propDecidable _) (propDecidable _) _ _ _ _ (e.surjective.forall (p := fun i => ∀ j, e' i (y j) ∈ O.comap (α : L →+* L'))).symm rfl (congrArg sInf (Set.ext fun c => and_congr_right' ?_))
    exact (e.surjective.exists (p := fun i => w927134 Ω ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) ∧ (¬ ∀ j, e' i (y j) ∈ O.comap (α : L →+* L')) ∧
      μ ((O.comap (α : L →+* L')).comap (e' i : R →+* L)) = c)).symm
  · obtain ⟨m, m0, g, w586492, h⟩ := w774495 l x
    exact ⟨m, m0, g, w586492, fun a ha => ⟨fun O o => by rw [w688735 h1 O o]; exact (h a ha).1 O o, (h a ha).2⟩⟩
  choose U T h using fun i => w200640 Ω R n z D ⟨co.fg, co.tb, Matrix.ext fun a b => (co.dual a b).trans (by simp [Matrix.one_apply])⟩ _ {none} (Option.elim · 1 y) ⟨none, rfl, one_ne_zero⟩ m m0 (g i)
    (((w706332 Ω R co.fg _ z D co _ m _).2.2 _ (hg i).1).2.1 _ _ fun O => ⟨le_rfl, by
      by_cases a : ∀ j, y j ∈ O
      · have e1 : (v885041 Ω y μ).v122109 O = 1 := if_pos fun _ => a
        have e2 : (v665522 Ω {none} (Option.elim · 1 y)).v122109 O = 1 := if_pos fun _ => (v187697 O).2 a
        omega
      · exact .inl (if_neg fun b => a ((v187697 O).1 (b ())))⟩) (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin d) * m + m, fun L _ _ _ _ e _ K D' w357546 O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := w549013 (algebraMap Ω L ∘ b) O
  have H1 := w017923 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ w803620.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact w647261 (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ w803620.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (w357546.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have cr := fun (u : I → Fin n → R) (g : I → L) => v537254 w676138 w824676 w102785 w357546 o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (w707046 D (u i))) g
    (by have w283160 := (w803620.w602138.v108763 tb co e w357546.dual).2.2 t u; rwa [dg, Matrix.det_one, one_mul] at w283160) fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩
  have hg' : ∀ i, O.valuation (e i (g (K i))) ≤ w803620.ht (algebraMap Ω L ∘ b) O * O.valuation (e i (w707046 D (u i)) / ∏ b, e i (u i b)) ^ m := fun i => by
    have r := w088164.v159054 (e i) O H1 (hT _) (hu i)
    rwa [w526082, map_div₀, map_prod] at r
  obtain ⟨a, a'⟩ := cr u (fun i => e i (g (K i))) hg'
  have k : w588642 D' O m (_ * π ^ (m - m ⌈/⌉ (if ∀ i j, e i (y j) ∈ O then 1 else 0 : ℕ))) _ := v224196 p hβ H1 a fun h1 of => a' h1 fun i c => w096400 (e i : R →+* L) O (hu' i (fun c m =>
    (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))) ((v187697 _).2 (of i)) c)
  by_cases c1 : ∀ i j, e i (y j) ∈ O
  · rw [if_pos c1] at k
    rwa [show v885041 Ω y μ I L e O = 1 from if_pos c1]
  rw [if_neg c1] at k
  by_cases c2 : v885041 Ω y μ I L e O = 0
  · rwa [c2]
  obtain ⟨i, w726233, e0⟩ : ∃ i, w927134 Ω (O.comap (e i : R →+* L)) ∧ μ (O.comap (e i : R →+* L)) = v885041 Ω y μ I L e O := by
    rw [v885041, if_neg c1] at c2 ⊢
    obtain ⟨-, i, a, -, b⟩ := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero c2))
    exact ⟨i, a, b⟩
  have am : m ⌈/⌉ v885041 Ω y μ I L e O ≤ m := (ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero c2)).2 (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero c2))
  obtain ⟨ϖ, w, w282519, w633333, hw⟩ := w284799 w824676 w840570 co w726233 m0 am (g := g (K i)) (by rw [← e0, ← w688735 h1 _ w726233]; exact (hg _).1 _ w726233)
  generalize m ⌈/⌉ v885041 Ω y μ I L e O = s at am hw
  have w747348 := (cr (Function.update u i w) (Function.update (fun i => e i (g (K i))) i (e i (g (K i) / ϖ ^ s))) fun j => by
    by_cases w828903 : j = i
    · subst w828903
      rw [w088164.v387518, map_pow, map_pow, map_div₀ _ (w707046 D w), map_prod] at hw
      simp only [Function.update_self]
      exact hw.trans (le_mul_of_one_le_left' H1)
    · simp only [Function.update_of_ne w828903]
      exact hg' j).1
  have w583709 : O.valuation (e i ϖ) ≤ O.valuation π := p.2.2 _ (not_le.1 fun l => w633333.not_ge (by
    rw [← map_one (O.comap (e i : R →+* L)).valuation, w088164.v387518, map_one, map_one]; exact l))
  have w462446 := w747348.smul (g' := (e i ϖ / π) ^ s) (γ' := w803620.ht (algebraMap Ω L ∘ b) O ^ (card I + card (Fin d) * m + m)) ((mul_le_of_le_one_left' (by
    rw [map_pow, map_div₀]; exact pow_le_one' (div_le_one_of_le₀ w583709 zero_le) _)).trans (pow_le_pow_right' H1 (Nat.le_add_right _ _)))
  convert w462446 using 1
  have := (map_ne_zero (e i)).2 w282519
  have := p.1
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase, pow_sub₀ _ p.1 am, map_div₀, map_pow, div_pow]
  field_simp
end w675311.K.w908027
