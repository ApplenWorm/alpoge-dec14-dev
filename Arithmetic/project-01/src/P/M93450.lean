import P.M32037
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra w687479 Ω] {E : IntermediateField ℚ w687479}
def v510590 (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid w687479 Ω).closure s
theorem w571802 {s : Set Ω} {a : Ω} : a ∈ v510590 s ↔ IsAlgebraic (Algebra.adjoin w687479 s) a := by
  rw [v510590, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem w509514 (s : Set Ω) : s ⊆ v510590 s := Matroid.subset_closure _ _ (subset_univ _)
theorem w346901 {s t : Set Ω} (h : s ⊆ v510590 t) : v510590 s ⊆ v510590 t := Matroid.closure_subset_closure_of_subset_closure h
theorem w885135 {s t : Set Ω} (h : s ⊆ t) : v510590 s ⊆ v510590 t := w346901 (h.trans (w509514 t))
theorem w365601 {s : Set Ω} {a : Ω} (h : a ∈ IntermediateField.adjoin w687479 s) : a ∈ v510590 s :=
  w571802.2 (IntermediateField.isAlgebraic_adjoin_iff.1
    (isAlgebraic_algebraMap (⟨a, h⟩ : IntermediateField.adjoin w687479 s)))
theorem w608003 {z : ι → Ω} {z' : κ → Ω} (h : range z ⊆ v510590 (range z')) : v857391 w687479 z ≤ v857391 w687479 z' :=
  (Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)
theorem w836838 [Fintype ι] (z : ι → Ω) : (range z).encard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp)
theorem w072893 [Fintype ι] (z : ι → Ω) : v857391 w687479 z ≤ Fintype.card ι := (Matroid.eRk_le_encard _ _).trans (w836838 z)
theorem w611526 {ξ : Fin N → Ω} : v658437 ξ ↔ (N : ℕ∞) ≤ v857391 w687479 ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [v857391, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard, ← image_univ,
      h.injective.encard_image]; simp
  · have a := w836838 ξ
    have b := Matroid.eRk_le_encard (AlgebraicIndependent.matroid w687479 Ω) (range ξ)
    rw [Fintype.card_fin] at a
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq ?_))
      (AlgebraicIndependent.matroid_indep_iff.1
        ((Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range ξ)).2 (b.antisymm (a.trans h))))
    rw [image_univ, a.antisymm (h.trans b)]; simp
theorem w330118 {ξ : Fin N → Ω} (h : v658437 ξ) {z : ι → Ω} (k : range ξ ⊆ range z) (r : v857391 w687479 z ≤ N) :
    range z ⊆ v510590 (range ξ) := fun a ha => by_contra fun n => by
  have := (Matroid.eRk_insert_eq_add_one (M := AlgebraicIndependent.matroid w687479 Ω) ⟨trivial, n⟩).ge.trans
    ((Matroid.eRk_mono _ (insert_subset ha k)).trans r)
  have := (add_le_add (w611526.1 h) le_rfl).trans this
  norm_cast at this; omega
theorem w099436 {Ω' : Type} [Field Ω'] [Algebra w687479 Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : w001567 w687479 z' ≤ w001567 w687479 z) (e : κ → ι)
    (k : v658437 (z ∘ e)) : v658437 (z' ∘ e) := algebraicIndependent_iff.2 fun p hp => algebraicIndependent_iff.1 k p
  ((aeval_rename e z p).symm.trans (h ((aeval_rename e z' p).trans hp)))
theorem w407519 {F : IntermediateField w687479 Ω} {a : ι → Ω} (h : ∀ i, a i ∈ F) (p : MvPolynomial ι w687479) : aeval a p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem w161922 {F : IntermediateField w687479 Ω} {a : Fin N → Ω} (h : ∀ i, a i ∈ F) (f j n) : ∀ l, w059429 f j a n l ∈ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun l => div_mem (by rw [← w079632]; exact w407519 ih _) (by rw [den, ← w079632]; exact w407519 ih _)
theorem w334399 {z : ι → Ω} {a : ι → w687479} (h : w001567 w687479 z ≤ w001567 w687479 a) {q : MvPolynomial ι w687479} (k : eval a q ≠ 0) :
    aeval z q ≠ 0 := fun e => k (h e)
theorem w668019 {J : Type} (s : Finset J) {q : J → MvPolynomial ι w687479} {d : ℕ} (h : ∀ j ∈ s, (q j).totalDegree ≤ d) :
    (∏ j ∈ s, q j).totalDegree ≤ s.card * d := (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

structure v921748 (O : ValuationSubring Ω) (r : Ω → w687479) : Prop where
  w628036 : Over w687479 O
  red : w540751 w687479 O r
theorem w389911 {z : ι → Ω} {a : ι → w687479} (h : w001567 w687479 z ≤ w001567 w687479 a) : ∃ O r, v921748 O r ∧ (∀ i, z i ∈ O) ∧ r ∘ z = a := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι w687479 →+* Ω, ∀ p, φ p = aeval z p :=
    ⟨(aeval z : MvPolynomial ι w687479 →ₐ[w687479] Ω).toRingHom, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : φ.range →+* w687479, ∀ p, g (φ.rangeRestrict p) = eval a p :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨eval a, fun p hp =>
      h ((hφ p).symm.trans (congrArg Subtype.val hp))⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  obtain ⟨O, hO, ρ, h1, h2⟩ := w955610.w593874 φ.range g
  have k : ∀ p x, aeval z p = x → ∃ hx : x ∈ O, ρ ⟨x, hx⟩ = eval a p := fun p x e => by
    rw [← hφ] at e; subst e
    exact ⟨hO ⟨p, rfl⟩, (h1 (φ.rangeRestrict p)).trans (hg p)⟩
  choose w628036 w456038 using fun c => k (C c) _ (aeval_C z c)
  choose m w475049 using fun i => k (X i) _ (aeval_X z i)
  refine ⟨O, fun x => if hx : x ∈ O then ρ ⟨x, hx⟩ else 0, ⟨w628036, w692192 w628036 ρ
    (fun c => (w456038 c).trans (eval_C c)) h2 fun _ hx => dif_pos hx⟩, m, funext fun i => ?_⟩
  rw [Function.comp_apply, dif_pos (m i), w475049, eval_X]
namespace v921748
variable {O : ValuationSubring Ω} {r : Ω → w687479} (P : v921748 O r) {z : ι → Ω}
include P
theorem ev (h : ∀ i, z i ∈ O) (q : MvPolynomial ι w687479) : eval (r ∘ z) q = r (aeval z q) := P.red.aeval P.w628036 h q
theorem v665726 : r 0 = 0 := by simpa using P.red.const 0
theorem w001567 (h : ∀ i, z i ∈ O) : w001567 w687479 z ≤ w001567 w687479 (r ∘ z) := fun q hq =>
  (P.ev h q).trans (by rw [show aeval z q = 0 from hq, P.v665726])
theorem w178353 {ξ η : Fin N → Ω} (h : ∀ i, ξ i ∈ O) (k : ∀ i, η i ∈ O) :
    w955610.w001567 w687479 (Sum.elim ξ η) ≤ w955610.w001567 w687479 (Sum.elim (r ∘ ξ) (r ∘ η)) :=
  Sum.comp_elim r ξ η ▸ P.w001567 (by rintro (i | i); exacts [h i, k i])
theorem v840495 [Fintype ι] (h : ∀ i, z i ∈ O) {D : ℕ} {a : Ω} (k : w357067 w687479 z D a) : a ∈ O := by
  have := k O P.w628036
  rwa [max_eq_left (show w874281 O z ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (h i)), one_pow,
    O.valuation_le_one_iff] at this
theorem v791575 {a b : Ω} (h : a ∈ O) (k : r a ≠ 0) (m : a * b ∈ O) : b ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, ((O.valuation_le_one_iff a).2 h).antisymm (not_lt.1 (mt (P.red.zero a h).2 k)), one_mul] at m
end v921748
def w397049 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type)
  [Field Ω] [Algebra w687479 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι w687479), 2 ≤ T → w943908 S T → Top S z →
  range z ⊆ v510590 (range (z ∘ e)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ ρ : MvPolynomial κ w687479, ρ.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) ρ ≠ 0 ∧ ∀ O r, v921748 O r → (∀ i, z (e i) ∈ O) → eval (r ∘ z ∘ e) ρ ≠ 0 → (∀ i, z i ∈ O) ∧ eval (r ∘ z) q ≠ 0
theorem w318804 (h : w299484) : w397049 := fun ι κ _ _ => (h ι κ).imp fun c h T S Ω _ _ z e q a b t al d n =>
  (h T S Ω z e q a b t (fun i => w571802.1 (al ⟨i, rfl⟩)) d n).imp fun ρ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun O r P m k => by
    rw [P.ev (z := z ∘ e) m] at k
    have w617143 := fun i => P.v791575 (w713358 P.w628036 (y := z ∘ e) m ρ) k (P.v840495 (z := z ∘ e) m (h3 i))
    refine ⟨w617143, fun q0 => k ?_⟩
    rw [← div_mul_cancel₀ (aeval (z ∘ e) ρ) n, P.red.mul _ (P.v840495 (z := z ∘ e) m h4) _ (w713358 P.w628036 w617143 q), ← P.ev w617143, q0,
      mul_zero]⟩

abbrev w287700 (N : ℕ) := (Fin N → w687479) → (Fin N → w687479) → Prop
def w929671 (P : w287700 N) (k : ℕ) : Set (w260135 N) := {q | q.totalDegree ≤ k ∧ ∀ a b, P a b → eval (Sum.elim a b) q = 0}
variable {P P' : w287700 N} {k k' : ℕ} {ξ η : Fin N → Ω}
theorem w662836.w684590 (h : w662836 (w929671 P k) (Sum.elim ξ η)) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : w662836 (w929671 P' k') (Sum.elim ξ η) :=
  fun q hq => h q ⟨hq.1.trans l, fun a b p => hq.2 a b (m a b p)⟩
theorem w582796.mono (h : w582796 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : w582796 ξ η k' P' := fun q d n =>
  let ⟨a, b, p, r⟩ := h q (d.trans l) n
  ⟨a, b, m a b p, r⟩
theorem w582796.on (h : w582796 ξ η k P) : w662836 (w929671 P k) (Sum.elim ξ η) := fun q hq => by_contra fun n =>
  let ⟨a, b, p, _, r⟩ := h q hq.1 n
  r (hq.2 a b p)
theorem w582796.v014755 {f f' : ℕ → E291425.v838904 w687479 N} {j n : ℕ} (h : w582796 ξ η k P) (m : ∀ a b, P a b → v364617 f j n a ∧ v364617 f' j n b) :
    v364617 f j n ξ ∧ v364617 f' j n η := by
  obtain ⟨a, b, p, i, -⟩ := h 1 (by simp) (by simp)
  refine ⟨w864893.2 ?_, w864893.2 ?_⟩
  · simpa [aeval_rename] using w334399 i (q := rename Sum.inl (w614456 f j n)) (by simpa [eval_rename] using w864893.1 (m a b p).1)
  · simpa [aeval_rename] using w334399 i (q := rename Sum.inr (w614456 f' j n)) (by simpa [eval_rename] using w864893.1 (m a b p).2)
theorem w582796.push {Φ Φ' : E291425.v838904 w687479 N} (e : Φ'.d = Φ.d) (h : w582796 ξ η (k * (2 * Φ.d)) P) (x : den Φ ξ ≠ 0)
    (y : den Φ' η ≠ 0) (m : ∀ a b, P a b → den Φ a ≠ 0 ∧ den Φ' b ≠ 0 ∧ P' (v089970 Φ a) (v089970 Φ' b)) :
    w582796 (v089970 Φ ξ) (v089970 Φ' η) k P' := fun q d n => by
  choose p p1 p2 using w379687 e
  obtain ⟨a, b, h1, h2, h3⟩ := h (p q) ((p1 q).trans (Nat.mul_le_mul_right _ d)) (mt (p2 q Ω ξ η x y).1 n)
  obtain ⟨m1, w066881, w894543⟩ := m a b h1
  exact ⟨_, _, w894543, fun Q hQ => (p2 Q _ a b m1 w066881).1 (h2 ((p2 Q Ω ξ η x y).2 hQ)), mt (p2 q _ a b m1 w066881).2 h3⟩
theorem w948136 (g : w979360) (N : ℕ) : ∃ c : ℕ, ∀ (T k : ℕ) (P P' : w287700 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω),
    2 ≤ T → Top (w929671 P' T) (Sum.elim ξ η) → (∀ a b, P a b → P' a b) → w662836 (w929671 P (k + T ^ c)) (Sum.elim ξ η) →
      w582796 ξ η k P := (g (Fin N ⊕ Fin N)).imp fun c g T k P P' Ω _ _ ξ η h t m o q d n => by
  obtain ⟨r, r1, r2, w080042⟩ := g T _ Ω _ h (fun _ h => h.1) t
  by_contra! H
  refine mul_ne_zero n r2 ((map_mul _ _ _).symm.trans (o (q * r) ⟨(totalDegree_mul _ _).trans (add_le_add d r1),
    fun a b p => ?_⟩))
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => H a b p (w080042 _ (fun q hq => hq.2 a b (m a b p)) h)
def w035300 (S : Set (w260135 N)) (m : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), v658437 ξ →
  w662836 S (Sum.elim ξ η) → v857391 w687479 (Sum.elim ξ η) ≤ m
theorem w035300.top {S : Set (w260135 N)} {m : ℕ} (h : w035300 S m) (i : v658437 ξ) (o : w662836 S (Sum.elim ξ η)) (r : m ≤ v857391 w687479 (Sum.elim ξ η)) :
    Top S (Sum.elim ξ η) := ⟨o, fun Ω' _ _ _ z' o' l => by
  have := h Ω' (z' ∘ Sum.inl) (z' ∘ Sum.inr) (w099436 l Sum.inl i)
  rw [Sum.elim_comp_inl_inr] at this
  exact (this o').trans r⟩
theorem w289716 (h : w818606) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : w693077 E p₀ D θ) [FiniteDimensional ℚ E] (Φ Φ' : E291425.v838904 w687479 N)
    (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (J : Type) [Fintype J] (cc : J → μ.X → w687479)
    (ψ : J → _), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → v658437 ξ →
    (∀ j, ∃ B, w043594 E R (ψ j) B ∧ aeval η B ≠ 0) →
    w582796 ξ η (Φ.d ^ c) (fun a b => w943200 Φ H a ∧ w943200 Φ' H b ∧ ∀ j, μ.v641011 (cc j) (ψ j) a b ≤ β₀) → ∃ q : w260135 N,
      q.totalDegree ≤ Fintype.card J * Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
        w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → w943200 Φ H a → w943200 Φ' H b →
          ∀ j, μ.v641011 (cc j) (ψ j) a b ≤ β₀ + 1 / R := (h N).imp
  fun c h E p₀ D θ μ _ Φ Φ' Ω _ _ ξ η R H β₀ J _ cc ψ a1 a2 a3 w560602 w531508 w142267 a7 t g => by
    choose B t1 t2 using t
    choose q w087246 w105579 w358612 using fun j => h E p₀ D θ μ Φ Φ' Ω ξ η R H β₀ (cc j) (ψ j) (B j) a1 a2 a3 w560602 w531508 w142267 a7 (t1 j) (t2 j)
      (g.mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2 j⟩) le_rfl)
    refine ⟨∏ j, q j, w668019 _ fun j _ => w087246 j, ?_, fun a b i n s s' j => w358612 j a b i ?_ s s'⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => w105579 j
    · rw [map_prod] at n; exact Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)
def w313887 {p₀ D : ℕ} {θ : ℝ} (μ : w693077 E p₀ D θ) (P : ℕ) {I : Type} (c : I → μ.X → w687479) : Prop := ∀ (J : Type) (s : Finset J)
  (ψ : J → (Fin N → w687479) → w687479) (a b : Fin N → w687479) (y : J → Fin N → w687479), s.card ≤ P → (∀ x, μ.τ x ∘ a = b) →
  (∀ j ∈ s, ψ j b ∈ E ∧ ψ j b ≠ 0 ∧ v154339 (ψ j b) ≤ θ * P ∧ ∀ i, μ.v641011 (c i) (ψ j) a (y j) ≤ 1 / P ^ 7) →
    ∃ x, ∀ j ∈ s, μ.v x (ψ j (y j) - ψ j b) < μ.v x (ψ j b)
theorem w759696 (h : w526387) (d : w473181) {p₀ D : ℕ} {θ : ℝ} (μ : w693077 E p₀ D θ) [FiniteDimensional ℚ E] (hE : finrank ℚ E ^ 2 ≤ D)
    (N : ℕ) {P : ℕ} (hP : 4 ≤ P) (hθ : 1 ≤ θ * P) :
    ∃ c : Fin (2 * P ^ 4 + 1) → μ.X → w687479, (∀ i x, c i x ∈ E) ∧ w313887 (N := N) μ P c := by
  have p : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have t : 0 < θ := pos_of_mul_pos_left (one_pos.trans_le hθ) (by linarith)
  obtain ⟨c, c1, c2⟩ := h E p₀ D θ μ (P ^ 4) t (Nat.one_le_pow _ _ (by omega)) ((Nat.le_self_pow two_ne_zero _).trans hE)
  obtain ⟨d1, d2, d3⟩ := d E p₀ D θ μ
  refine ⟨c, c1, fun J s ψ a b y k e m => c2 J s (fun j => ψ j b) (fun j => ψ j (y j)) (θ * P) (1 / P ^ 7) (fun j hj => ?_) ?_⟩
  · obtain ⟨m1, w066881, w894543, w258653⟩ := m j hj
    refine ⟨m1, w066881, w894543, fun i => (d2 _ (fun x => (μ.τ x).symm (c i x * ψ j b)) _).trans ?_⟩
    have := w258653 i
    simp only [w693077.v641011, e] at this
    rwa [d1, d3 hE _ fun x => mul_mem (c1 i x) m1, zero_add]
  · have k' : (s.card : ℝ) ≤ P := by exact_mod_cast k
    have w182631 : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ P * (3 * (P : ℝ) ^ 4 * (1 / P ^ 7) + 6 * (θ * P) / (θ * P ^ 4)) := by gcongr <;> linarith
      _ = 9 / P ^ 2 := by field_simp; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)

end w901613.K
