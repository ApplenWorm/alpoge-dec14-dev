import P.M45289
import P.M48444
import P.M19837
import P.M14224
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module w341306 w341306.w618655
open Fintype (card)
namespace w675311.E
namespace w836303
open w263788 (v276258 v458770 w514042)
attribute [local irreducible] w141595
variable {s N d e : ℕ} (c : ℕ) (ζ : Fin e → v973332 s N → Fin (d + 1))
def w732350 (d : ℕ) : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N) → ℕ := Sum.elim (fun _ => d) fun _ => c * (d - 1)
section
variable {A B : Type} [CommRing A] [CommRing B] (F : w572068 s N A)
def v881710 : Matrix (Fin N × Fin N) (Fin e) A := .of fun r t => eval (fun q => ((ζ t q : ℕ) : A)) (w514042 F r)
def v840495 := v458770 c fun t => v276258 F fun q => ((ζ t q : ℕ) : A)
theorem v357690 (ψ : A →+* B) : v881710 ζ (map ψ F) = (v881710 ζ F).map ψ ∧ ∀ n, w626225 (v840495 c ζ (map ψ F)) n e = (w626225 (v840495 c ζ F) n e).map ψ := by
  have z : ∀ t, (ψ ∘ fun q => ((ζ t q : ℕ) : A)) = fun q => ((ζ t q : ℕ) : B) := fun t => funext fun q => map_natCast ψ _
  refine ⟨Matrix.ext fun r t => ?_, fun n => Matrix.ext fun α p => ?_⟩
  · rw [Matrix.map_apply, v881710, v881710, Matrix.of_apply, Matrix.of_apply, ← w263788.w116663, z]
  · simp only [Matrix.map_apply, w626225, Matrix.of_apply, v840495, ← coeff_map, map_mul, map_monomial, map_one, w263788.w818388, w263788.w234202, z]
variable {F}
theorem hom (o : v119115) (h : w294144 d F) (j) : (v840495 c ζ F j).IsHomogeneous (w732350 c d j) := by
  have a : ∀ z, (v276258 F z).IsHomogeneous d := fun z => (mem_homogeneousSubmodule d _).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
    (mem_homogeneousSubmodule d _).2 (((o.w553143 s N d).2 A F h).1 β)) (w263788.w090596 h z))
  obtain j | j := j
  · rw [v840495, v458770, w732350, Sum.elim_inl, Sum.elim_inl]
    exact a _
  · rw [v840495, v458770, w732350, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c (fun _ => a _) _ _
end
section
variable {k : Type} [Field k] {F : w572068 s N k} (w779923 : w566519) (w592866 : ζ.Surjective) (w085608 : (d.factorial : k) ≠ 0) (h : w294144 d F)
include w779923 w592866 w085608 h
theorem w950841 {I : _} (n : (w141780 I F).det ≠ 0) (y : Fin N × Fin N → k) (z : ∀ t, ∑ r, v881710 ζ F r t * y r = 0) : y = 0 := by
  have e : w393319 (.of fun i j => y (i, j)) F = ∑ r : Fin N × Fin N, C (y r) * w514042 F r := by
    simp only [w393319, w514042, Finset.mul_sum, ← Fintype.sum_prod_type', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have q := (w779923 s N d k _ w085608 (w248965 h (.of fun i j => y (i, j)))).1 (w592866.forall.2 fun t => by
    simp only [e, map_sum, map_mul, eval_C, mul_comm (y _)]
    exact z t)
  exact Matrix.eq_zero_of_mulVec_eq_zero n (funext fun r => (w643057.co (.of fun i j => y (i, j)) F I r).symm.trans (by rw [q]; rfl))
theorem w750667 (r : v589840 c (w553143 d F)) (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K) : ¬ w662836 (gen (v840495 c ζ F)) φ x := fun o => by
  have a : ∀ β, w553143 d F β ∈ Submodule.span k (Set.range fun t => v276258 F fun q => ((ζ t q : ℕ) : k)) := fun β =>
    Submodule.span_mono (Set.range_subset_iff.2 (w592866.forall.2 fun t => Set.mem_range.2 ⟨t, by rw [w238639, v276258]⟩)) ((w779923 s N d k F w085608 h).2 β)
  choose w hw using fun β => (Submodule.mem_span_range_iff_exists_fun k).1 (a β)
  have m : ∀ j, v840495 c ζ F j ∈ gen (v840495 c ζ F) := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ι, κ, n⟩ := r K φ x ⟨o.1, fun f hf => o.2 f ((Ideal.span_le.2 (Set.range_subset_iff.2 fun β => hw β ▸
    sum_mem fun t _ => Submodule.smul_of_tower_mem _ _ (m (.inl t))) : _ ≤ gen (v840495 c ζ F)) hf)⟩
  have := w263788.w835024 (gen (v840495 c ζ F)) (fun a t => C (w (ι a) t)) (fun t b => pderiv (κ b) (v276258 F fun q => ((ζ t q : ℕ) : k))) fun ι => m (.inr (ι, κ))
  simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
  exact n (o.2 _ this)
end
theorem w923779 {K : Type} [Field K] {F : w572068 s N K} {b u : ℕ} {T : ℝ} (t : 2 ≤ T) (h : w213904 b T u F) (u1 : 1 ≤ u) (a1 : card (v973332 s N) ≤ u) (a2 : c ≤ u) (a3 : c.factorial ≤ u)
    (w560602 : d ≤ u) (w531508 : s + 1 ≤ u) (w142267 : e ≤ u) : (∀ r j, w943200 b T (24 * u ^ 4) (v881710 ζ F r j)) ∧ ∀ α p, w943200 b T (24 * u ^ 4) (w626225 (v840495 c ζ F) (fun j => e - w732350 c d j) e α p) := by
  obtain ⟨p1, p2, w042049, w182631⟩ := v754230 u1 a1 a2 a3
  have z : ∀ j q, w943200 b T u ((ζ j q : ℕ) : K) := fun j q => w943200.v284890 t ((ζ j q).is_le.trans w560602)
  have l := fun j => h.v121055 t (m := u) (G := fun q => if q.1 = 0 then X q.2 else C ((ζ j q : ℕ) : K)) fun q => by
    split_ifs
    exacts [w213904.X t _ u1, w213904.v454453 (α := 0) (fun _ => Nat.zero_le _) (z j q)]
  have l' : ∀ j, w213904 b T (11 * u ^ 4) (v840495 c ζ F j) := Sum.forall.2 ⟨fun j => (l j).up t p2, fun j => (w213904.det t fun i m => (l (j.1 i)).w107538 t (j.2 m)).up t w042049⟩
  exact ⟨fun r j => ((w213904.v078602 t (m := u) (((Fintype.card_fin _).trans_le w531508).trans Nat.lt_two_pow_self.le) fun i => (w213904.X t _ u1).mul (h.w107538 t _)).ev t (z j)).up t w182631,
    fun α p => (((w213904.v454453 (k := u) (fun v => (w960985 p.2 v).trans ((Nat.sub_le _ _).trans w142267)) (w943200.v122109 t)).mul (l' p.1)).v325187 t _).up t (by omega)⟩
theorem v879687 (k : w087046) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : ∃ c, Computable c ∧ ∀ σ, ∃ e u p m, e = f (σ * σ + σ) + (σ + 1) ^ (σ * σ + σ) + (σ * σ + σ) ∧
    u = e + σ.factorial ∧ p = (e + 1) ^ σ ∧ m = e + e + p + (e + p * p) * p ∧ c σ = g m * (1 + 1) + (0 + (u * (24 * u ^ 4) + 1)) + 1 + (e + e + 1 + m * m + m * m) := by
  have add := fun {f g} a b => ((k f g).2 a b).1
  have mul := fun {f g} a b => ((k f g).2 a b).2.1
  have pow := fun {f g} a b => ((k f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have n := @Computable.const ℕ ℕ _ _
  have a := add (mul i i) i
  have e := add (add (hf.comp a) (pow (add i (n 1)) a)) a
  have u := add e ((k _ _).2 i i).2.2.2
  have p := pow (add e (n 1)) i
  have m := add (add (add e e) p) (mul (add e (mul p p)) p)
  exact ⟨_, add (add (add (mul (hg.comp m) (n (1 + 1))) (add (n 0) (add (mul u (mul (n 24) (pow u (n 4)))) (n 1)))) (n 1))
    (add (add (add (add e e) (n 1)) (mul m m)) (mul m m)), fun σ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
end w836303
open w836303 in
theorem w490705 : v119115 → w990209 → w408253 → w866278 → w566519 → w063965 := by
  rintro o w802353 ⟨f, hf, w007793⟩ ⟨g, hg, w833695⟩ w779923
  obtain ⟨C₀, hC, k⟩ := v879687 w802353.w382273 hf hg
  refine ⟨C₀, hC, fun σ s N n d a b K _ _ F sz _ w281695 M H M0 H1 sF go => ?_⟩
  obtain ⟨e, u, p, m, he, hu, hp, hm, hc⟩ := k σ
  have cN : N - (n + 1) ≤ σ := by omega
  generalize N - (n + 1) = c at go cN ⊢
  generalize C₀ σ = C' at hc ⊢
  have v1 : card (v973332 s N) ≤ σ * σ + σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← add_one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v2 : (d + 1) ^ card (v973332 s N) ≤ (σ + 1) ^ (σ * σ + σ) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) v1)
  have v3 : 0 < (σ + 1) ^ (σ * σ + σ) := by positivity
  have w490815 : c.factorial ≤ σ.factorial := Nat.factorial_le cN
  have w269817 : ∀ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), w732350 c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul cN (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have w623771 : ∀ x ≤ e, card (w463224 N x) ≤ p := fun x a => (w074208 _ fun α h => w960985 ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have w094963 : ∀ α ∈ F.support, ∀ v, α v ≤ d := fun α h v =>
    (Finset.single_le_sum (f := fun i => α (v.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)).trans_eq (w643057.w800665.1 (w281695.w248965 h) v.1)
  have w224244 := (w074208 _ w094963).trans v2
  have w247127 : card (Fin N × Fin N) + card (Fin e) ≤ m := by
    have : N * N ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have w187560 : card (w463224 N e) + card (Σ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), w463224 N (e - w732350 c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((w623771 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => w623771 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add le_rfl (Nat.mul_le_mul (v6 _ (by omega) _ cN) (v6 _ (by omega) _ cN))
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := v973332 s N → Fin (d + 1)) (β := Fin e) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨ζ, w592866⟩ : ∃ ζ : Fin e → v973332 s N → Fin (d + 1), ζ.Surjective := ⟨_, Function.invFun_surjective ε.injective⟩
  obtain ⟨t, β, w277002, w067630, ex⟩ := v929462 (u := u) H1 (by omega) (by omega) (fun α h v => (w094963 α h v).trans (by omega)) sF
  obtain ⟨s1, s2⟩ := w923779 c ζ t ex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have un : ∀ O : ValuationSubring K, O.valuation ((M * d.factorial : ℕ) : K) = 1 → O.valuation (M : K) = 1 ∧ (d.factorial : IsLocalRing.ResidueField O) ≠ 0 := fun O h => by
    have q : IsUnit ((M : O) * (d.factorial : O)) := (O.valuation_eq_one_iff _).2 (by simpa using h)
    exact ⟨by simpa using (O.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left q), by simpa using ((isUnit_of_mul_isUnit_right q).map (IsLocalRing.residue O)).ne_zero⟩
  have mu : ∀ (O : ValuationSubring K) (F₀ : w572068 s N O), map O.subtype F₀ = F → w294144 d (map (IsLocalRing.residue O) F₀) := fun O F₀ q =>
    (support_map_subset _ _).trans ((support_map_of_injective F₀ O.subtype_injective).ge.trans (q ▸ w281695.w248965 :))
  have T1 : 1 ≤ ((2 * H) ^ u) ^ (24 * u ^ 4) := one_le_pow₀ (by linarith)
  have w064955 := Nat.mul_pos M0 d.factorial_pos
  obtain ⟨B₁, e1, r1⟩ := w833695 m _ _ K (v881710 ζ F) _ _ w247127 w064955 T1 (fun i j => (s1 i j).size w277002 w067630) fun O h => by
    obtain ⟨F₀, q, -, I, n⟩ := go O (un O h).1
    rw [← q, (v357690 c ζ F₀ _).1]
    refine v187697 O _ ?_
    rw [← (v357690 c ζ F₀ _).1]
    refine w950841 ζ w779923 w592866 (un O h).2 (mu O F₀ q) (I := I) ?_
    rw [((o.w547636 s N O F₀).2.2.2.2.2.1 _ _).2.2.1]
    exact (RingHom.map_det _ _).symm.trans_ne (n.map (IsLocalRing.residue O)).ne_zero
  obtain ⟨B₂, e2, r2⟩ := w833695 m _ _ K (w626225 (v840495 c ζ F) (fun j => e - w732350 c d j) e) _ _ w187560 w064955 T1 (fun i j => (s2 i j).size w277002 w067630) fun O h => by
    obtain ⟨F₀, q, rk, -⟩ := go O (un O h).1
    rw [← q, (v357690 c ζ F₀ _).2]
    refine v187697 O _ ?_
    rw [← (v357690 c ζ F₀ _).2]
    have hm := hom c ζ o (mu O F₀ q)
    obtain ⟨⟨τ, -, hτ⟩, -⟩ := o.w553143 s N d
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    rw [show w910061 (IsLocalRing.residue O) (w553143 d F₀) = w553143 d (map (IsLocalRing.residue O) F₀) from funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [w910061, hτ, coeff_map, coeff_map, hτ]] at rk
    exact w244363 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (w007793 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, w269817 j⟩) (w750667 c ζ w779923 w592866 (un O h).2 (mu O F₀ q) rk) e (by omega) _
      (isHomogeneous_monomial _ (w097175.1 α.2))) e (isHomogeneous_monomial _ (w097175.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, w223984, y2⟩ := w566256 (c := C') (Sum.elim (Sum.elim (fun α : F.support => F.coeff α) fun i : Fin (d + 1) => ((i : ℕ) : K))
    (Sum.elim (Function.uncurry B₁) (Function.uncurry B₂))) (by
      have x1 := Nat.mul_le_mul (le_add_self.trans w247127) (le_self_add.trans w247127)
      have w838305 := Nat.mul_le_mul (le_add_self.trans w187560) (le_self_add.trans w187560)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin (d + 1)]
      omega)
  refine ⟨e, by omega, y, ⟨fun α => or_iff_not_imp_left.2 fun q => w223984 (.inl (.inl ⟨α, mem_support_iff.2 q⟩)), fun t q => ((ζ t q : ℕ) : K), fun r t => B₁ t r,
    fun t => ⟨fun q => .inr (w223984 (.inl (.inr (ζ t q)))), fun r => .inr (w223984 (.inr (.inl (t, r))))⟩, w263788.v232864.2 fun r r' => ?_, fun l => ⟨_, fun j => ⟨(w626589 _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (v083616 _ γ).imp_right fun ⟨β, q⟩ => q ▸ w223984 (.inr (.inr (⟨j, β⟩, _)))⟩, X_pow_eq_monomial.trans (w333840 _ _ (fun j => ⟨hom c ζ o w281695.w248965 j,
        Nat.sub_add_cancel ((w269817 j).trans (by omega))⟩) e2 ⟨.single l e, w097175.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun i => ?_⟩
  · simpa only [Matrix.mul_apply, Matrix.one_apply, v881710, Matrix.of_apply, mul_comm, eq_comm] using congrFun (congrFun e1 r') r
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  generalize |(discr K : ℝ)| = D at r1 r2 D1 ⊢
  have w979360 := one_le_mul_of_one_le_of_one_le H1 D1
  have G2 := one_le_mul_of_one_le_of_one_le T1 D1
  have w792351 := le_mul_of_one_le_right (zero_le_one.trans H1) D1
  have w172155 := le_mul_of_one_le_left (zero_le_one.trans D1) H1
  have R : 1 ≤ finrank ℚ K := finrank_pos
  have l1 : ((2 * H) ^ u) ^ (24 * u ^ 4) * D ≤ w236842 (0 + (u * (24 * u ^ 4) + 1)) (finrank ℚ K) (H * D) := by
    refine le_trans ?_ (w802353.w848280 0 0 _ 0 _ _ 0 R w979360).2.2.2.2.1
    rw [w236842, pow_zero, pow_one, ← pow_mul, pow_succ (2 * (H * D))]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith) (by positivity)
  have w079641 := (((w802353.w848280 (g m) _ _ _ 0 _ _ R G2).2.2.1 le_rfl le_rfl l1).trans ((w802353.w848280 (g m) _ _ _ 1 _ 0 R w979360).2.2.2.2.2.2.1 (one_mul _).ge).1).trans
    ((w802353.w848280 _ C' _ _ 0 _ _ R w979360).2.2.1 (by omega) le_rfl le_rfl)
  have w166225 := ((le_mul_of_one_le_right (zero_le_one.trans T1) D1).trans (w802353.w848280 (g m) 0 _ 0 0 _ 0 R G2).1).trans w079641
  have w285968 := (v754230 (u := u) (by omega) le_rfl le_rfl le_rfl).1
  have w408590 : ∀ j ≤ d, v074912 (w236842 C' (finrank ℚ K) (H * D)) (j : K) ∧ w932892 (M * d.factorial) fun O : ValuationSubring K => (j : K) ∈ O := fun j h =>
    ⟨w074002.mono ((w943200.v284890 t (by omega)).size w277002 w067630) w166225, fun O _ => natCast_mem O j⟩
  obtain q | ⟨(α | j) | x | x, q⟩ := y2 i
  · rw [q, ← Nat.cast_zero]
    exact w408590 0 d.zero_le
  all_goals rw [← q]
  · exact ⟨w074002.mono (sF α) (w792351.trans (w802353.w848280 C' 0 _ 0 0 _ 0 R w979360).1), fun O h => (go O (un O h).1).elim fun F₀ x =>
      Set.mem_of_eq_of_mem ((congrArg (·.coeff α.1) x.1).symm.trans (coeff_map _ _ _)) (F₀.coeff α.1).2⟩
  · exact w408590 j j.is_le
  · exact ⟨w074002.mono (r1 _ _).1 w079641, (r1 _ _).2⟩
  · exact ⟨w074002.mono (r2 _ _).1 w079641, (r2 _ _).2⟩
end w675311.E
