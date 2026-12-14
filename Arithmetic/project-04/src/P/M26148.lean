import P.M27906
import P.M90400

set_option autoImplicit false
noncomputable section
namespace w258468.w067974.V
open IntermediateField GT w955610 Set w803620 w803620.w217887
open w258468.W (w199358 w488775)
open Fintype (card)
theorem w079781 {τ : Type} [Fintype τ] (p : ℕ → Set τ → Prop) (h : ∀ i, p i ∅) : ∃ i ≤ card τ, ∃ A, p (i + 1) A ∧ ∀ a ∉ A, ¬ p i (insert a A) := by
  by_contra! q
  have : ∀ j ≤ card τ + 1, ∃ A : Set τ, A.ncard = j ∧ p (card τ + 1 - j) A := fun j l => by
    induction j with
    | zero => exact ⟨∅, ncard_empty _, h _⟩
    | succ j ih =>
      obtain ⟨A, e, a⟩ := ih (by omega)
      obtain ⟨b, n, c⟩ := q (card τ - j) (by omega) A (by rwa [show card τ - j + 1 = card τ + 1 - j by omega])
      exact ⟨_, by rw [ncard_insert_of_notMem n, e], by rwa [Nat.add_sub_add_right]⟩
  obtain ⟨A, e, -⟩ := this _ le_rfl
  have := ncard_le_card A
  rw [Nat.card_eq_fintype_card] at this
  omega
def w733626 (C : ℕ → ℕ) (m c N : ℕ) : ℕ := ((C N + 1) * m + m + (c * (C N + 1) + c)) * N
theorem w671028 (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N : ℕ) : N ≤ w733626 C m c N := Nat.le_mul_of_pos_left _ (by omega)
theorem w180749 (C : ℕ → ℕ) {m : ℕ} (h : 0 < m) (c N i : ℕ) : N ≤ (w733626 C m c)^[i] N := Function.id_le_iterate_of_id_le (w671028 C h c) i N
theorem w375114 {P D V : ℕ → ℕ} (hP : ∀ s, P s ≤ w199358 6 (100 ^ 1) s) (hD : ∀ s, D s ≤ w199358 6 (100 ^ 1) s) (hV : ∀ s, V s ≤ w199358 6 (100 ^ 1) s) {s q d m r i : ℕ} (h : q + d ≤ s) (m0 : 0 < m) (hm : m ≤ 2 ^ 2 ^ (d + 14))
    (hr : r ≤ D (s + m)) (hi : i ≤ q) : (w733626 (fun N => V (P (N * N) + P (N * N) * D (P (N * N) + N))) m ((s + q + 1) * m))^[i + 1] (s + m + (s + q + 1) * m + r + 4) * r ≤ w199358 6 (100 ^ 3 * (s + 1)) s := by
  have a1 : w488775 6 4 s m := hm.trans (w488775.pow w488775.v952775 (w488775.pow w488775.v952775 (w488775.add w488775.v570375 w488775.v952775)))
  have a2 : w488775 6 5 s (s + m) := w488775.add w488775.v570375 a1
  have a3 : w488775 6 107 s (s + m + (s + q + 1) * m + r + 4) := w488775.v639272 (w488775.add (w488775.add a2 (w488775.mul (w488775.v639272 (w488775.add w488775.v570375 w488775.v570375)) a1)).mono (hr.trans (w488775.v987712 (hD _) a2)))
  generalize (s + q + 1) * m = c at a3 ⊢
  generalize e : w733626 _ m c = f
  have w560602 := fun i => e ▸ w180749 _ m0 c (s + m + c + r + 4) i
  have w531508 := w488775.v987712 (w488775.v549216 (k := 6) (j := 400) (fun i => f^[i] (s + m + c + r + 4)) (fun i => by
    have := w560602 i
    rw [Function.iterate_succ_apply']
    generalize f^[i] _ = N at this ⊢
    have w747348 : w488775 6 101 N (P (N * N)) := w488775.v987712 (hP _) (w488775.mul (j := 0) w488775.v570375 w488775.v570375)
    have w583709 : w488775 6 202 N (D (P (N * N) + N)) := w488775.v987712 (hD _) (w488775.add w747348 w488775.v570375)
    have w462446 : w488775 6 305 N (V (P (N * N) + P (N * N) * D (P (N * N) + N)) + 1) := w488775.v639272 (w488775.v987712 (hV _) (w488775.add (j := 203) w747348.mono (w488775.mul w747348.mono w583709)))
    exact e ▸ (w488775.mul (w488775.add (w488775.add (w488775.mul w462446 w488775.v570375) w488775.v570375) (w488775.add (w488775.mul w488775.v570375 w462446) w488775.v570375)) w488775.v570375).mono) (i + 1)) a3
  exact (w488775.mul w531508 (le_trans (by have := w560602 (i + 1); omega) w531508)).mono (by omega)
section
variable {F B L σ ι : Type} [Field F] [Field B] [Field L] [Algebra F B]
theorem v857391 {U : Submodule F B} (f : U.FG) {r : ℕ} {ψ : Fin r → B} (li : LinearIndependent F ψ) (h : ∀ i, ψ i ∈ U) : r ≤ Module.finrank F U := by
  have := Module.Finite.iff_fg.2 f
  simpa using (LinearIndependent.of_comp U.subtype (v := fun i => (⟨ψ i, h i⟩ : U)) li).fintype_card_le_finrank
theorem w455305 {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {p : MvPolynomial σ F} {C : ℕ} (d : p.totalDegree ≤ C) : MvPolynomial.aeval u p ∈ U ^ C := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun α a => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (pow_le_pow_right' (Submodule.one_le.2 h1) ((MvPolynomial.le_totalDegree a).trans d) ?_)
  rw [Finsupp.sum]
  induction α.support using Finset.cons_induction with
  | empty => simp
  | cons i s n ih => rw [Finset.prod_cons, Finset.sum_cons, pow_add]; exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (h i) _) ih
theorem w427383 (α : B →+* L) (O : ValuationSubring L) {a b : B} (h : (O.comap α).valuation a ≤ (O.comap α).valuation b) : O.valuation (α a) ≤ O.valuation (α b) :=
  let ⟨c, e⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h; (O.valuation_le_iff _ _).2 ⟨⟨α c, c.2⟩, (map_mul α _ _).symm.trans (congrArg α e)⟩
theorem w373349 {K' : Type} [Field K'] [Algebra K' L] (β : F →+* K') (α : B →+* L) (h : ∀ a, algebraMap K' L (β a) = α (algebraMap F B a)) {θ : B} :
    (adjoin F {θ} = ⊤ → ∀ x, α x ∈ adjoin K' {α θ}) ∧ ∀ (O : ValuationSubring L) χ, w862183 (O.comap α) θ χ → w862183 O (α θ) (χ.map β) := by
  have ev : ∀ (p : Polynomial F) (x : B), α (Polynomial.aeval x p) = Polynomial.aeval (α x) (p.map β) := fun p x => Polynomial.map_aeval_eq_aeval_map (RingHom.ext h) p x
  refine ⟨fun e x => (adjoin_le_subfield F {θ} (K := (adjoin K' {α θ}).toSubfield.comap α) (range_subset_iff.2 fun c => ?_) (singleton_subset_iff.2 (mem_adjoin_simple_self _ _))) (e.ge trivial),
    fun O χ ⟨a, b, c, d⟩ => ⟨a.map β, by rw [← ev, b, map_zero], fun n => by rw [Polynomial.coeff_map, h]; exact c n, ?_⟩⟩
  · exact show α _ ∈ adjoin K' {α θ} from h c ▸ IntermediateField.algebraMap_mem _ _
  · rw [Polynomial.derivative_map, ← ev, ← O.valuation.map_one, ← α.map_one]
    exact le_antisymm (w427383 α O (d.trans (map_one _).symm).le) (w427383 α O (d.trans (map_one _).symm).ge)
variable (F) in
def w760178 [Fintype σ] [Fintype ι] (u : σ → B) (b : ι → B) (C : ℕ) : Prop := ∃ (p : MvPolynomial σ F) (θ φ : B) (χ : Polynomial (adjoin F (range u))), MvPolynomial.aeval u p ≠ 0 ∧ p.totalDegree ≤ C ∧
  adjoin (adjoin F (range u)) {θ} = ⊤ ∧ φ ≠ 0 ∧ ∀ O, Over F O → O.valuation φ * ht b O ≤ ht u O ^ C ∧ ((∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → w862183 O θ χ)
theorem w726247 {Λ P Q : Type} [Algebra F L] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ}
    (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) {f v : Λ ⊕ Fin (c * C + c) → L} (v0 : ∀ l, v l ≠ 0) (h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = f l * v l)
    {G : L} {h : O.ValueGroup} (g1 : w588642 D O m G (h ^ c)) (g2 : ∀ q, w588642 D O m (G * x q) (h ^ c)) (w731638 : ∀ π : _ → P, w588642 D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ O.valuation (v (.inr l))) : w588642 D O (C * m + m) (G ^ C * (∏ l, f l) * G) (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹ := by
  obtain ⟨u, hu, u0, w012213⟩ := w549013 x O
  have h1 : w588642 D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  choose f' hf' w160708 using h2
  have h3 : w588642 D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := w601208 (o := o) le_rfl C (w683382 α ρ G (w404386 D m (h ^ c) F o) w731638 C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, O.valuation (v (.inl l)))⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, w012213, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine v759039 ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero _).2 (v0 _))
    have := Finset.pow_card_le_prod Finset.univ (fun l => O.valuation (v (.inr l))) _ fun l _ => hb l
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => w160708 l, w661896 _ _ _ u0 v0] at h4
theorem v122109 [Algebra F L] [Fintype σ] [Fintype ι] {U : Submodule F B} (h1 : 1 ∈ U) {u : σ → B} (h : ∀ i, u i ∈ U) {b : ι → B} {C : ℕ} {f φ : B} (w085608 : f ≠ 0) (hf : f ∈ U ^ C) (w425015 : φ ≠ 0)
    (α : B →ₐ[F] L) {O : ValuationSubring L} {w : Option σ → L} (e : ∀ a, w a = α (a.elim f⁻¹ u)) {b' : ι → L} (e' : ∀ i, α (b i) = b' i)
    (d : (O.comap (α : B →+* L)).valuation φ * ht b _ ≤ ht u _ ^ C) : (∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α f * v) ∧ O.valuation v = ht w O) ∧
      ∃ v ≠ 0, (∃ f' ∈ U ^ (C + 1), α f' = α φ * v) ∧ ht b' O ≤ O.valuation v := by
  have m : ∀ a ∈ U ^ C, ∀ b ∈ U, a * b ∈ U ^ (C + 1) := fun a p b q => pow_succ U C ▸ Submodule.mul_mem_mul p q
  constructor
  · obtain ⟨v, w573381, v0, ev⟩ := w549013 w O
    refine ⟨v, v0, ?_, ev⟩
    rcases w573381 with rfl | ⟨_ | a, rfl⟩
    · exact ⟨_, m _ hf _ h1, by rw [map_mul, map_one]⟩
    · exact ⟨_, Submodule.pow_mem_pow _ h1 _, by rw [e, ← map_mul, one_pow]; exact congrArg α (mul_inv_cancel₀ w085608).symm⟩
    · exact ⟨_, m _ hf _ (h a), by rw [map_mul, e]; rfl⟩
  · obtain ⟨v, w573381, v0, ev⟩ := w549013 u (O.comap (α : B →+* L))
    have q : ∀ a, (O.comap (α : B →+* L)).valuation a ≤ ht b _ → O.valuation (α a) ≤ O.valuation (α (v ^ C / φ)) := fun a q => w427383 (α : B →+* L) O (by
      rw [map_div₀, le_div_iff₀ ((Valuation.pos_iff _).2 w425015), map_pow, ev, mul_comm]
      exact (mul_le_mul' le_rfl q).trans d)
    refine ⟨α (v ^ C / φ), (map_ne_zero α).2 (div_ne_zero (pow_ne_zero _ v0) w425015), ⟨_, m _ (Submodule.pow_mem_pow _ (show v ∈ U from ?_) _) _ h1, by rw [← map_mul, mul_div_cancel₀ _ w425015, mul_one]⟩,
      w161048 (by simpa using q 1 ((map_one _).trans_le (w017923 _ _))) fun i => e' i ▸ q _ (w647261 _ _ i)⟩
    rcases w573381 with rfl | ⟨a, rfl⟩
    exacts [h1, h a]
end
set_option maxHeartbeats 400000 in
theorem v044035 (hP : w896348) (hD : w164138) (hC : w224932) {F Ω R B σ₀ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Fintype σ₀] (w971688 : v021549 Ω R) (ge : v775441 Ω R) {r : ℕ} {ψ : Fin r → R} (bi : w450223 Ω ψ)
    {m l s C : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : v499093 j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) {u : σ₀ → B}
    (hu : ∀ i, ∃ π : Equiv.Perm _, w059037 ψ (j ∘ π) / w059037 ψ j = u i) (w601501 : w760178 F u (algebraMap Ω B ∘ b) C) :
    w225957 F Ω R (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → w387038 z D → (∀ π : Equiv.Perm _, w161820 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • w059037 ψ (ι ∘ π))) → w909576 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  intro L _ _ _ _ ι w360757 σ _ _ z D g w586492 w357546 hg
  obtain ⟨w271445, -⟩ := hC F Ω R w971688 ge r ψ bi _ B j pj
  obtain ⟨p, θ, φ, χ, w085608, dp, w245187, w425015, w601501⟩ := w601501
  have h1 : (1 : B) ∈ Submodule.span F (range fun π : Equiv.Perm (Fin s × Fin r) => w059037 ψ (j ∘ π) / w059037 ψ j) := Submodule.subset_span ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self w271445]⟩
  have h2 := fun i => Submodule.subset_span (R := F) (mem_range.2 (hu i))
  have le : adjoin F (range u) ≤ Φ F ψ j := adjoin.mono _ _ _ (range_subset_iff.2 hu)
  have pos : 0 < (C + 1) * m + m := Nat.add_pos_right _ hm
  obtain ⟨w277002, -⟩ := hC F Ω R w971688 ge r ψ bi _ L ι w360757
  choose α β hα cα hβ using v357690 (F := F) hP hC w971688 ge bi pj w360757
  have im := fun l => w373349 ((β l).comp (IntermediateField.inclusion le).toRingHom) (α l : B →+* L) (fun a => hβ l (IntermediateField.inclusion le a)) (θ := θ)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC w971688 ge bi hs w360757 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp ((im l).1 w245187 (j i a))
  have w628036 : ∀ l {O}, Over F O → Over F (O.comap (α l : B →+* L)) := fun l O o a => show α l _ ∈ O from (α l).commutes a ▸ o a
  have a0 : IsIntegral (Φ F ψ ι) ((α (.inl ⟨0, pos⟩) : B →+* L) θ) := (al.isAlgebraic θ).isIntegral.map_of_comp_eq (β _) _ (RingHom.ext (hβ _))
  have w452268 := w551484 (top _) (minpoly.monic a0) (minpoly.aeval _ _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin ((C + 1) * m + m) ⊕ Fin (c * (C + 1) + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = w059037 ψ (ι ∘ π) / w059037 ψ ι :=
    ⟨fun π => ⟨w059037 ψ (ι ∘ π) / w059037 ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have w541791 : adjoin F (range x) = ⊤ := w018858 (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  obtain ⟨w, hw⟩ : ∃ w : Option σ₀ → Φ F ψ j, ∀ a, algebraMap _ B (w a) = a.elim (MvPolynomial.aeval u p)⁻¹ u := ⟨fun a => a.elim
    ⟨_, le (inv_mem (algebra_adjoin_le_adjoin F _ ((Algebra.adjoin_range_eq_range_aeval F u).ge ⟨p, rfl⟩)))⟩ fun i => ⟨_, le (subset_adjoin _ _ ⟨i, rfl⟩)⟩, fun a => by cases a <;> rfl⟩
  have w784294 : ∀ l a, algebraMap _ L (β l (w a)) = α l (a.elim (MvPolynomial.aeval u p)⁻¹ u) := fun l a => (hβ l _).trans (congrArg (α l) (hw a))
  have w400965 : g • w059037 ψ ι ≠ 0 := smul_ne_zero w586492 w277002
  have w979360 : (g • w059037 ψ ι) ^ (C + 1) * (∏ l, α l (l.elim (fun _ => MvPolynomial.aeval u p) fun _ => φ)) * (g • w059037 ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ w400965) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 (by cases l; exacts [w085608, w425015]))) w400965
  refine ⟨hD F (Φ F ψ ι) L σ _ _ z D x _ (fun l a => β (.inl l) (w a)) _ w357546 (w547571 w541791) w452268 pos w979360 (fun l => ⟨_, _, top _, fun O o h => (im (.inl l)).2 O χ ?_⟩) fun O o => ?_, w452268⟩
  · have h : ∀ a : Option σ₀, a.elim (MvPolynomial.aeval u p)⁻¹ u ∈ O.comap (α (.inl l) : B →+* L) := fun a => show α _ _ ∈ O from w784294 _ a ▸ h a
    have o := w628036 (.inl l) o
    generalize O.comap (α (.inl l) : B →+* L) = O at h o ⊢
    refine (w601501 O o).2 (fun i => h (some i)) (le_antisymm ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (fun _ _ => o _) fun i => h (some i))) ?_)
    have := (O.valuation_le_one_iff _).2 (h none)
    rwa [Option.elim, map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 w085608)] at this
  have h0 : ∀ π : Equiv.Perm _, w588642 D O m (g • w059037 ψ ι * (w059037 ψ (ι ∘ π) / w059037 ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ w277002]
    exact hg π O o
  have h3 : w588642 D O m (g • w059037 ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  have q := fun l => v122109 h1 h2 w085608 (w455305 h1 h2 dp) w425015 (α l) (w := algebraMap _ L ∘ fun a => β l (w a)) (w784294 l) (b' := algebraMap Ω L ∘ b) (fun i => cα l (b i)) (w601501 _ (w628036 l o.2)).1
  choose v v0 v1 v2 using fun l => (q (.inl l)).1
  choose v' w579066 w247127 w187560 using fun l => (q (.inr l)).2
  simp only [← v2]
  exact w726247 o.2 α _ (algebraMap _ L ∘ x) (v := Sum.elim v v') (Sum.forall.2 ⟨v0, w579066⟩) (Sum.forall.2 ⟨v1, w247127⟩) h3
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [w938532 α hα π]; exact h0 _) w187560
theorem fin (hF : w846000) (hR : w243048) (hP : w896348) (hD : w164138) (hN : w969590) (hC : w224932) {k Ω R τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} (w442252 : v021549 k Ω) (tb : IsTranscendenceBasis k t) (w971688 : v021549 Ω R) (ty : IsTranscendenceBasis Ω y) (ge : v775441 Ω R)
    {m c r l N₀ : ℕ} (hm : 0 < m) {b : Fin l → Ω} (w320200 : range b ⊆ range t) {ψ : Fin r → R} (bi : w450223 Ω ψ)
    (hb : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), w225957 k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => w767388 k t y ι m c b (g • w059037 ψ ι)) (h4 : 4 ≤ N₀) (C : ℕ → ℕ)
    (hB : ∀ N ≥ N₀, ∀ (A : Set τ) [Fintype ↥Aᶜ] (F : IntermediateField k Ω), F = adjoin k (t '' A) → w225957 F Ω R (Fin N × Fin r) fun B _ _ _ _ j => let z := Z (fun i : ↥Aᶜ => t i) y j
      Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B ∧ ∀ D, w387038 (k := F) z D → ∀ u : ↥Aᶜ ⊕ (Fin N × Fin r) × κ → B, IsTranscendenceBasis F u →
        (∀ i, ∃ g g', w161820 D m (fun O => ht z O ^ c) g ∧ w161820 D m (fun O => ht z O ^ c) g' ∧ g / g' = u i) → w760178 F u z (C N)) :
    ∃ i ≤ card τ, w225957 k Ω R (Fin ((w733626 C m c)^[i + 1] N₀ * r)) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, w909576 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  classical
  have := w684624 k Ω
  obtain ⟨i, hi, A, w382937, w544947⟩ := w079781 (fun i A => ∀ (Λ : Type) [Fintype Λ], card Λ ≤ (w733626 C m c)^[i] N₀ → w225957 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ k ψ ι) (algebraMap Ω L ∘ t) A)
    fun _ Λ _ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  refine ⟨i, hi, ?_⟩
  have h5 := w180749 C hm c N₀ i
  rw [Function.iterate_succ_apply'] at w382937 ⊢
  generalize (w733626 C m c)^[i] N₀ = N at w382937 w544947 h5
  obtain ⟨F, n, s, e, hs, top, w580646, w995763⟩ := v036057 tb A
  have w772004 : F = adjoin k (t '' A) := by
    rw [← F.lift_top, ← top, lift_adjoin, ← range_comp, image_eq_range, ← e.surjective.range_comp]
    exact congrArg (adjoin k <| range ·) (funext hs)
  have := w684624 k F
  have w563421 : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have w735378 : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := w563421 L i hi
    exact w817848 (ha ▸ E.algebraMap_mem a)
  have w983202 : ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], w225957 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => ∃ g ≠ (0 : Ω), ∃ D, w387038 (k := F) (Z (fun i : ↥Aᶜ => t i) y ι) D ∧
      ∀ π : Equiv.Perm _, w161820 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • w059037 ψ (ι ∘ π)) := fun Λ _ _ L _ _ _ _ ι w360757 => by
    obtain ⟨g, w586492, hg⟩ := hb Λ
    obtain ⟨fL, -, -, w951282, -⟩ := hP.2 Ω R w971688 ge L _ ι w360757
    have w268104 : v021549 k L := v021549.trans w442252 fL
    obtain ⟨D', w608077, -⟩ := (hF F L (v021549.top F w268104) _ (Z (fun i : ↥Aᶜ => t i) y ι) (w398686 w995763 (w951282 κ y ty))).1
    refine ⟨g, w586492, D', w608077, fun π O o => ?_⟩
    obtain ⟨-, -, -, w517820, -⟩ := hP.2 Ω R w971688 ge L _ (ι ∘ π) (w407911 w360757 π)
    obtain ⟨D₁, f₁, -⟩ := (hF k L w268104 _ (Z t y (ι ∘ π)) (w398686 tb (w517820 κ y ty))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact w563421 L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR k F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact w608077) e2).2 O o _ _ _).1 (hg L _ (w407911 w360757 π) D₁ f₁ O o.v105279)
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R w971688 (Fin N × Fin r)
  obtain ⟨w271445, le, -⟩ := hC F Ω R w971688 ge r ψ bi (Fin N) B j pj
  have ev : ∀ i, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact w735378 B _ i hi
    refine by_contra fun q => w544947 i hi fun Λ _ hs L _ _ _ _ ι w360757 => by_contra fun nd => q ?_
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin N × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin N]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, w066048⟩ := hP.2 Ω R w971688 ge L _ ι w360757
    obtain ⟨α, hα⟩ := w066048 B _ j ε pj
    have n1 : IsAlgebraic (adjoin (Φ k ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨w382937 Λ (hs.trans (w671028 C hm c N)) L ι w360757, h⟩))
    have a1 : ∀ a : Φ k ψ ι, IsAlgebraic (Φ F ψ j) ((α : L →+* B) (algebraMap _ L a)) := fun a =>
      w817848 (le Λ ε (w533356 ψ (α.restrictScalars F) (j' := j ∘ ε) hα a (w983049 ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ j) ((α : L →+* B) a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i'))).mpr (w735378 B _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ j)) (α.commutes (t i))).mp (w249451 (α : L →+* B) a1 a2 n1)
  obtain ⟨w560602, hB⟩ := hB N h5 A F w772004 B j pj
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : k, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap k Ω d)) := fun d => w817848 ((Φ F ψ j).algebraMap_mem (algebraMap k F d))
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => w249451 (algebraMap Ω B) a1 (forall_mem_range.2 ev) (tb.isAlgebraic_field.isAlgebraic a)
    exact ⟨fun x => w249451 (RingHom.id B) a3 (fun x hx => w817848 hx) (w560602.isAlgebraic x)⟩
  obtain ⟨g, w586492, D, w900527, hg⟩ := by
    letI := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
    exact @w983202 (Fin N) _ _ B _ _ _ (.of_algebraMap_eq fun _ => rfl) j pj
  have hz : ∀ O, Over F O → ht (algebraMap Ω B ∘ b) O ≤ ht (Z (fun i : ↥Aᶜ => t i) y j) O := fun O o => w161048 (w017923 _ _) fun a => by
    obtain ⟨i, e⟩ := w320200 ⟨a, rfl⟩
    rw [Function.comp_apply, ← e]
    by_cases hi : i ∈ A
    · obtain ⟨d, e⟩ := w563421 B i hi
      exact ((O.valuation_le_one_iff _).2 (e ▸ o d)).trans (w017923 _ _)
    · exact w647261 (Z (fun i : ↥Aᶜ => t i) y j) O (.inl ⟨i, hi⟩)
  have := isAlgebraic_adjoin_iff_top.1 al
  obtain ⟨S, hS, w014643⟩ := exists_isTranscendenceBasis_subset (R := F) (range fun π : Equiv.Perm (Fin N × Fin r) => w059037 ψ (j ∘ π) / w059037 ψ j)
  obtain ⟨η⟩ := Cardinal.eq.1 (w900527.tb.cardinalMk_eq w014643)
  have hu := fun i => hS (η i).2
  have hg' := fun π O (o : w927134 F O) => (hg π O o).mono (pow_le_pow_left' (hz O o.2) c)
  obtain ⟨p, θ, φ, χ, w747348, w583709, w462446, w810668, w623347⟩ := hB D w900527 _ (w014643.comp_equiv η) fun i => let ⟨π, e⟩ := hu i; ⟨_, _, hg' π, hg' 1, by
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 w586492)]; exact e⟩
  have w544947 := v044035 hP hD hC w971688 ge bi c hm b (h4.trans h5) j pj al hu ⟨p, θ, φ, χ, w747348, w583709, w462446, w810668, fun O o => ⟨(mul_le_mul' le_rfl (hz O o)).trans (w623347 O o).1, (w623347 O o).2⟩⟩
  intro L _ _ _ _ ι₀ p₀
  have cd : card ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) = w733626 C m c N := by simp [w733626]
  obtain ⟨ι, w360757⟩ : ∃ ι : ((Fin ((C N + 1) * m + m) ⊕ Fin (c * (C N + 1) + c)) × Fin N) × Fin r → R →ₐ[Ω] L, v499093 ι :=
    ⟨_, w407911 p₀ (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, cd, Fintype.card_fin]))⟩
  obtain ⟨g, w586492, D', w608077, hg⟩ := w983202 _ L ι w360757
  have w544947 := w544947 L ι w360757
  obtain ⟨g1, g2⟩ := @w544947 _ (_) (_) _ D' g w586492 w608077 hg
  have w465623 : AlgebraicIndependent (Φ k ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (w382937 _ cd.le L ι w360757) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, w143137, w864767⟩ := v456095 (W := Φ k ψ ι) (E := Φ F ψ ι) rfl rfl w580646 w465623
  refine ⟨Φ k ψ ι, hN k F (Φ F ψ ι) (Φ k ψ ι) φ n s w580646.1 top (w349861 (E := Φ k ψ ι) rfl) ⟨w143137, w864767⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => w817848 (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => w059037 ψ (ι ∘ π) / w059037 ψ ι, IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => w817848 (subset_adjoin Ω _ (subset_adjoin k _ h))
  exact w249451 (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end w258468.w067974.V
