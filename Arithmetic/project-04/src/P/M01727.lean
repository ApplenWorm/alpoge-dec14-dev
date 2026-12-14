import P.M61470
import P.M95326
import P.M07212
import P.M19154
import P.M96194
import P.M23253
set_option autoImplicit false

noncomputable section
namespace w258468.w137454.C
open IntermediateField Set Module w803620 w692857.P
theorem w866949 {k N ι : Type} [Field k] [Field N] [Algebra k N] [Fintype ι] {n w : ℕ} {D : Fin n → Derivation k N N} {ν : ι → N} {θ : N} (hθ : w161820 D w (fun O => (ht ν O)⁻¹) θ) (l : ι) :
    θ * ν l ∈ w392597 D w := w106561.2 fun O o => (hθ O o).imp fun u h => ⟨h.1, by
  rw [map_mul, ← inv_mul_cancel₀ (zero_lt_one.trans_le (le_max_left _ _ : 1 ≤ ht ν O)).ne', mul_right_comm]
  exact mul_le_mul' h.2 (w647261 _ _ l)⟩
theorem v833724 (mul : w258468.P.w224452) (w703119 : w258468.P.w220016) (w641148 : w803620.w710439) (w761743 : w803620.w942037) (w676138 : w803620.w846000) : w258468.C.w878625 := by
  intro mp pr n k N _ _ _ _ z D _ _ tb du ac gt v ev
  classical
  have := mp k N N gt.1 gt
  have fin : Finite (N ≃ₐ[k] N) := .of_injective _ AlgEquiv.coe_algHom_injective
  refine ⟨fin, ?_⟩
  have := Fintype.ofFinite (N ≃ₐ[k] N)
  obtain ⟨K, ga, fd, dg⟩ : ∃ K : IntermediateField k N, IsGalois K N ∧ FiniteDimensional K N ∧ finrank K N = Nat.card (N ≃ₐ[k] N) :=
    ⟨FixedPoints.intermediateField (N ≃ₐ[k] N), IsGalois.of_fixed_field N _, inferInstanceAs (FiniteDimensional (FixedPoints.subfield (N ≃ₐ[k] N) N) N),
      (FixedPoints.finrank_eq_card _ N).trans Nat.card_eq_fintype_card.symm⟩
  have al : ∀ a : N, IsAlgebraic K a := fun a => .of_finite _ a
  obtain ⟨z', w995763, m'⟩ := w230606 tb K (by rwa [adjoin_self])
  obtain ⟨D', f', -⟩ := (w676138 k N gt.1 _ z' w995763).1
  have f : w387038 (k := k) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨D₀, μ, f₀, -, hμ⟩ := mul k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f'
  have key : ∀ m (g : K), w141995 D₀ μ m (fun _ => 1) g ↔ K.val g ∈ w392597 D' m := fun m g => by
    have := hμ Unit 0 0 m g
    simp only [zpow_zero] at this
    exact this.trans w106561.symm
  obtain ⟨l, -, g₀, w586492, hg⟩ := (w703119 k K N ga _ (fun i => ⟨z' i, m' i⟩) D' f').2 gt _ fun o : Option (Fin n) => K.val (o.elim 1 fun i => ⟨z' i, m' i⟩)
  generalize (fun i => (⟨z' i, m' i⟩ : K)) = x at f₀ hg
  have d₀ : (Matrix.of fun i j => D₀ i (x j)) = 1 := Matrix.ext fun a b => (f₀.dual a b).trans Matrix.one_apply.symm
  obtain ⟨μ', p1, p2⟩ : ∃ μ' : ValuationSubring K → ℕ, (∀ O, (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = 1) ∧
      ∀ O, ¬ (∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O) → μ' O = μ O := ⟨fun O => if ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O then 1 else μ O, fun _ h => if_pos h, fun _ h => if_neg h⟩
  have s1 : ∀ o : Option (Fin n), w872511.v160468 D₀ μ' l (g₀ * o.elim 1 x) := fun o O a b π i => by
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · have m : ∀ j, x j ∈ O := fun j => q _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ j)))
      refine ⟨fun j => ⟨x j, m j⟩, ?_⟩
      show _ ≤ O.valuation (Matrix.of fun i j => D₀ i (x j)).det ^ l
      rw [d₀, Matrix.det_one, map_one, one_pow, O.valuation_le_one_iff]
      exact mul_mem (mul_mem (q _ (Finset.mem_insert_self _ _)) (by cases o; exacts [O.one_mem, m _])) (pow_mem π.2 _)
    · obtain ⟨u, m, t⟩ := (key l _).2 (by rw [map_mul]; exact w866949 hg o) O ⟨a, b⟩ π ((w405995 O a π).1 i)
      rw [one_mul, ← p2 O q] at t
      exact ⟨fun j => ⟨u j, m j⟩, t⟩
  have s2 : ∀ m g, w872511.v160468 D₀ μ' m g → K.val g ∈ w392597 D' m := fun m g h => (key m g).1 fun O o π p => by
    obtain ⟨u, t⟩ := h O o.1 o.2 ⟨π, (O.valuation_le_one_iff π).1 p.2.1.le⟩ ((w405995 O o.1 _).2 p)
    refine ⟨fun j => u j, fun j => (u j).2, le_trans ?_ (t.trans (one_mul _).ge)⟩
    by_cases q : ∀ t ∈ insert g₀ (Finset.univ.image x), t ∈ O
    · rw [p1 O q, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, map_mul, map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' p.2.1.le _)
    · exact le_of_eq (by rw [p2 O q])
  have w504903 := pr n k K x D₀ f₀.fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) f₀.tb d₀ μ' _ p1
    ⟨l, v784864 f₀.tb fun i => subset_adjoin k _ ⟨_, _, s1 (some i), s1 none, ((mul_div_mul_left _ _ w586492).trans (div_one _)).symm⟩⟩ _ le_rfl
  rw [← dg]
  refine w006725 finrank_pos ?_
  generalize 2 ^ 2 ^ (n + 12) = m at w504903
  obtain ⟨y, ty, my⟩ := w230606 f₀.tb {a | ∃ g g', w872511.v160468 D₀ μ' m g ∧ w872511.v160468 D₀ μ' m g' ∧ a = g / g'} (v784864 f₀.tb fun _ => w504903.ge mem_top).1
  choose g g' r r' e using my
  obtain rfl := funext e
  have L := w761743 k N gt.1 _ z' D' f'
  have mu := fun a => (L a).2.1
  obtain ⟨c, c0, hc⟩ := (L 0).2.2.1 _ z D f
  let ν := Module.finBasis K N
  obtain ⟨w, w579066, θ, w010263, hθ⟩ := (w641148 k N gt.1 _ z' D' f' _ ν).1 gt
  have t := w866949 hθ
  obtain ⟨J, w513829⟩ := Filter.eventually_atTop.1 ev
  have l₀ : Fin (finrank K N) := ⟨0, finrank_pos⟩
  have sp : ∀ j, Submodule.span k {g | GT.v703907 D j g} = w392597 D j := fun j => le_antisymm (Submodule.span_le.2 fun _ => w824401.w667854) fun _ h => Submodule.subset_span (w824401.v675756 (w106561.1 h))
  have := w361913 mu K ν (g := fun a => K.val (g a)) (g' := fun a => K.val (g' a)) (by simpa only [Function.comp_def, map_div₀] using ty.1.map' (f := K.val) Subtype.val_injective)
    (fun a => div_mem (g a).2 (g' a).2) (fun a => ⟨s2 _ _ (r a), s2 _ _ (r' a)⟩) (mul_ne_zero w010263 (pow_ne_zero J (mul_ne_zero w010263 (ν.ne_zero l₀)))) (pow_ne_zero _ c0)
    (fun l => by rw [mul_right_comm]; exact w374822 mu (t l) (t l₀) J) (w + w * J) (w761743 k N gt.1 _ z D f _).1 fun x => (hc _ x).1
  exact v952775 finrank_pos ((Nat.cast_le.2 this).trans (sp _ ▸ w513829 _ (((Nat.le_mul_of_pos_left J w579066).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _))))
end w258468.w137454.C
