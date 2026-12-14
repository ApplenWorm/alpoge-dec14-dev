import P.M99138
import P.M24247
import P.M88544

set_option autoImplicit false
noncomputable section
namespace w581521.H.w328453
open Polynomial w810138.w250134 w581521.N
variable {K L R : Type} [Field K] [Field L] [CommRing R] {j : R →+* L} {π : R} {O : ValuationSubring L}

theorem w305471 {a b : L} (h : O.valuation (a - b) < 1) (hb : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem (O.mem_of_valuation_le_one _ h.le) hb
theorem v759039 {a : L} (h : a ∈ O) : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem w332052 {a : L} (h : a ∈ O) (h' : a⁻¹ ∈ O) (a0 : a ≠ 0) : O.valuation a = 1 :=
  (v759039 h).eq_or_lt.resolve_right fun l => (O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 l)).elim a0 (· h')
theorem w324116 {g : L ≃+* L} (a : ∀ b ∈ O, O.valuation (g b - b) < 1) (c : L) (hb : g c ∈ O) : c ∈ O := by_contra fun n => by
  have l : O.valuation c⁻¹ < 1 := O.mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv])))
  have := O.valuation.map_add_lt (a _ (O.mem_of_valuation_le_one _ l.le)) l
  rw [sub_add_cancel, map_inv₀ g, ← O.mem_nonunits_iff, O.mem_nonunits_iff_or, inv_inv, inv_eq_zero, g.map_eq_zero_iff] at this
  exact this.elim (fun e => n (e ▸ zero_mem O)) (· hb)

def w387077 (O : ValuationSubring L) : Subgroup (L ≃+* L) where
  carrier := {g | ∀ b ∈ O, O.valuation (g b - b) < 1}
  one_mem' b _ := show O.valuation (b - b) < 1 by rw [sub_self, map_zero]; exact zero_lt_one
  mul_mem' {g h} a c b hb := by
    have := O.valuation.map_add_lt (a (h b) (w305471 (c b hb) hb)) (c b hb)
    rwa [sub_add_sub_cancel] at this
  inv_mem' {g} a b hb := by
    obtain ⟨c, rfl⟩ := g.surjective b
    rw [O.valuation.map_sub_swap, show g⁻¹ (g c) = c from g.symm_apply_apply c]
    exact a c (w324116 a c hb)

theorem w173725 {g : L ≃+* L} {u : L} (h : g u = u) (i : ℕ) : (g ^ i) u = u := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ]; exact (congrArg (g ^ i) h).trans ih
theorem w443008 {g : L ≃+* L} {b : L} (s : Finset L) (h : ∀ i, (g ^ i) b ∈ s) {d : ℕ} (hd : s.card ≤ d) :
    (g ^ d.factorial) b = b := by
  have key : ∀ a c, a < c → c ∈ Finset.range (d + 1) → (g ^ a) b = (g ^ c) b → (g ^ d.factorial) b = b := fun a c l hc e => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
    obtain ⟨q, hq⟩ := Nat.dvd_factorial r.succ_pos (show r + 1 ≤ d by have := Finset.mem_range.1 hc; omega)
    rw [add_assoc, pow_add] at e
    rw [hq, pow_mul]
    exact w173725 ((g ^ a).injective e).symm q
  obtain ⟨a, ha, c, hc, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (d + 1)) (t := s)
    (by rw [Finset.card_range]; omega) (f := fun i => (g ^ i) b) fun i _ => h i
  exact ne.lt_or_gt.elim (key a c · hc e) (key c a · ha e.symm)

theorem w199536 (hn : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1) {g : L ≃+* L} (hg : g ∈ w387077 O) {b u : L} (hu : g u = u) {r : ℕ}
    (w575353 : r ≠ 0) (hr : (g ^ r) b = b) (e : O.valuation (g b - b) = O.valuation u) : g b = b := by
  by_contra ne
  have u0 : O.valuation u ≠ 0 := e ▸ O.valuation.ne_zero_iff.2 (sub_ne_zero.2 ne)
  have c1 : O.valuation ((g b - b) / u) = 1 := by rw [map_div₀, e, div_self u0]
  have := O.valuation.map_sum_lt (s := Finset.range r) one_ne_zero fun i _ =>
    pow_mem hg i _ (O.mem_of_valuation_le_one _ c1.le)
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => show (g ^ i) ((g b - b) / u) = ((g ^ (i + 1)) b - (g ^ i) b) / u by
      rw [map_div₀, map_sub, w173725 hu, pow_succ]; rfl, ← Finset.sum_div, Finset.sum_range_sub fun i => (g ^ i) b, hr,
    show (g ^ 0) b = b by rw [pow_zero]; rfl, sub_self, zero_div, zero_sub, O.valuation.map_neg, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, map_mul, hn r w575353, c1, mul_one] at this
  exact this.false

theorem w804278 {b : L} (h : b ∈ Subfield.closure (Set.range j)) : ∃ x y, j x / j y = b := by
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h
  exact ⟨x, y, e⟩
theorem w698947 (hj : Function.Injective j) : w046834 (Subfield.closure (Set.range j)) j := by
  refine ⟨hj, fun x => ⟨⟨_, Subfield.subset_closure ⟨x, rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := w804278 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem w069928 [Algebra K L] [IsDomain R] [Algebra.IsAlgebraic K L] [UniqueFactorizationMonoid R] (hF : w046834 K j) (hπ : Prime π)
    (h : Over j π O) {g : L ≃+* L} (i : w231743 j O g) : g ∈ w387077 O := fun _ hb =>
  w231743.lo (fun x => (h x).1) (g := (g : L →+* L)) i (let ⟨_, q⟩ := v807956 hF hπ h hb; ⟨_, q⟩)

variable [CharZero L] {σ : Type} {T : σ → L}

theorem w903021 {S : Subfield L} (h : ∀ i, T i ∈ S) {a : L} (ha : a ∈ v436134 T) : a ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (Set.range_subset_iff.2 h) ha
theorem w943958 (hT : IsTranscendenceBasis ℚ T) {S : Subfield L} (h : ∀ i, T i ∈ S) : Algebra.IsAlgebraic S L :=
  have := hT.isAlgebraic_field
  ⟨fun a => IsIntegral.isAlgebraic ((w912447 (algebraMap S L)).2 fun O hO =>
    (w912447 (algebraMap (v436134 T) L)).1 (Algebra.IsIntegral.isIntegral (R := v436134 T) a) O fun x => hO ⟨_, w903021 h x.2⟩)⟩
def w107386 (g : L ≃+* L) (h : ∀ i, g (T i) = T i) : L ≃ₐ[v436134 T] L :=
  .ofRingEquiv (f := g) fun x => w903021 (S := (g : L →+* L).eqLocusField (.id L)) h x.2

variable [IsAlgClosed L]

theorem v224228 (f : K →+* L) (hK : ∀ x, f x ∈ O) {τ : L} (t0 : τ ≠ 0) (l : O.valuation τ < 1)
    (al : Algebra.IsAlgebraic (Subfield.closure (Set.range (eval₂RingHom f τ))) L) {ω : K} (w579066 : ω ≠ 0) :
    ∃ κ ∈ w387077 O, κ τ = f ω * τ ∧ ∀ x, κ (f x) = f x := by
  have res : ∀ s, O.valuation s < 1 → ∀ P : K[X], O.valuation (P.eval₂ f s - f (P.coeff 0)) < 1 := fun s l P => by
    rw [← w758821, map_mul]
    exact w718029 (v759039 (w047497 hK (O.mem_of_valuation_le_one _ l.le) _)) l
  have h : Over (eval₂RingHom f τ) X O := fun P => ⟨w305471 (res τ l P) (hK _), ⟨fun h => X_dvd_iff.2 <| by_contra fun n =>
    h.ne (w630896 (res τ l P) (w332052 (hK _) (map_inv₀ f _ ▸ hK _) ((_root_.map_ne_zero f).2 n))), fun e => by
      have := res τ l P
      rwa [X_dvd_iff.1 e, map_zero, sub_zero] at this⟩⟩
  have inj : Function.Injective (eval₂RingHom f τ) := (injective_iff_map_eq_zero _).2 fun P e => by_contra fun p0 => by
    obtain ⟨n, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor p0 irreducible_X
    rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X] at e
    exact nd ((h Q).2.1 (by
      rw [coe_eval₂RingHom, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0), map_zero]; exact zero_lt_one))
  have hF := w698947 inj
  obtain ⟨κ, hκ⟩ : ∃ κ : L ≃+* L, ∀ P, κ (eval₂RingHom f τ P) = P.eval₂ f (f ω * τ) := by
    letI := (eval₂RingHom f τ).toAlgebra
    haveI : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.2 inj
    haveI : IsAlgClosure K[X] L := ⟨inferInstance, ⟨w799386 hF⟩⟩
    letI := invertibleOfNonzero w579066
    refine ⟨IsAlgClosure.equivOfEquiv L L (algEquivCMulXAddC ω 0).toRingEquiv, fun P =>
      (IsAlgClosure.equivOfEquiv_algebraMap L L _ P).trans ?_⟩
    change eval₂ f τ (aeval (C ω * X + C 0) P) = _
    rw [← comp_eq_aeval, eval₂_comp]
    simp
  have l' : O.valuation (f ω * τ) < 1 := map_mul O.valuation _ _ ▸ w718029 (v759039 (hK _)) l
  obtain ⟨g, hg⟩ := w851289 (K := Subfield.closure (Set.range (eval₂RingHom f τ))) (fun x => (hF.mem x).imp fun _ => .symm)
    (fun x => (h x).1) (κ : L →+* L) (fun P => (hκ P).symm ▸ w305471 (res _ l' P) (hK _)) (by
      rintro _ ⟨b, rfl⟩ i
      obtain ⟨P, e⟩ := hF.w298752 i
      rw [← e, RingHom.coe_coe, hκ, ← sub_sub_sub_cancel_right _ _ (f (P.coeff 0))]
      exact O.valuation.map_sub_lt (res _ l' P) (res τ l P))
  have e : ∀ P : K[X], (g.toRingEquiv.trans κ) (P.eval₂ f τ) = P.eval₂ f (f ω * τ) := fun P =>
    (congrArg κ (hF.v905798 g P)).trans (hκ P)
  exact ⟨g.toRingEquiv.trans κ, w069928 hF prime_X h hg, by simpa only [eval₂_X] using e X,
    fun x => by simpa only [eval₂_C] using e (C x)⟩

omit [IsAlgClosed L] [CharZero L] in
theorem w035289 [DecidableEq σ] {i₀ : σ} (h : Over (w059768 T) (MvPolynomial.X i₀) O) {b : L}
    (hb : b ∈ Subfield.closure (Set.range (w059768 (Function.update T i₀ 0)))) : b ∈ O := by
  have z : ∀ (T : σ → L) (y : MvPolynomial σ ℤ), w059768 T (MvPolynomial.aeval (Function.update MvPolynomial.X i₀ 0) y) =
      w059768 (Function.update T i₀ 0) y := fun T y => by
    rw [w576856, w576856, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    by_cases e : i = i₀ <;> simp [e]
  obtain ⟨x, y, rfl⟩ := w804278 hb
  by_cases w253539 : w059768 (Function.update T i₀ 0) y = 0
  · rw [w253539, div_zero]; exact zero_mem _
  refine w616424 (w := w059768 (Function.update T i₀ 0) y) (z T y ▸ h.v791575 fun ⟨w, e⟩ => w253539 ?_) ?_
  · have := z (Function.update T i₀ 0) y
    rw [e, Function.update_idem] at this
    rw [← this]
    simp
  · rw [mul_div_cancel₀ _ w253539, ← z]
    exact (h _).1

theorem w723203 : w632331 := by
  intro σ L _ _ _ _ _ T hT i₀ E O s ι w465394 h hι w521514
  classical
  have := hT.isAlgebraic_field
  have hF := w042532 hT.1
  have d := w065117 hT.1 h
  have := w196243 (K := v436134 T) (L := L)
  have t0 : T i₀ ≠ 0 := hT.1.ne_zero i₀
  have l : O.valuation (T i₀) < 1 := d.lt
  have fin : (⋃ b ∈ (s : Set L), Set.range fun g : L ≃ₐ[v436134 T] L => g b - b).Finite :=
    s.finite_toSet.biUnion fun b _ => ((w046667 b).comp (· - b)).range_finite
  choose! e k he using fun c (c0 : c ≠ 0) => d.v121985 (Algebra.IsIntegral.isIntegral c) c0
  obtain ⟨m, m0, hm⟩ : ∃ m, 0 < m ∧ ∀ c ∈ fin.toFinset, c ≠ 0 → e c ∣ m := ⟨(fin.toFinset.sup e).factorial,
    Nat.factorial_pos _, fun c hc c0 => Nat.dvd_factorial (he c c0).1 (Finset.le_sup hc)⟩
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (T i₀) m0
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (ι τ / τ) w465394
  have w416359 : τ ≠ 0 := fun e => t0 (by rw [← hτ, e, zero_pow m0.ne'])
  have w247127 : ω ^ (E * m) = 1 := by rw [pow_mul, hω, div_pow, ← map_pow, hτ, hι, div_self t0]
  let w450000 := Subfield.closure (Set.range (w059768 (Function.update T i₀ 0)))
  have hk : ∀ i, i ≠ i₀ → T i ∈ algebraicClosure w450000 L := fun i n =>
    algebraMap_mem (algebraicClosure w450000 L) ⟨T i, Subfield.subset_closure ⟨MvPolynomial.X i, by simp [n]⟩⟩
  obtain ⟨κ, w643137, w456038, w475049⟩ := v224228 (O := O) (algebraMap (algebraicClosure w450000 L) L) (fun x =>
    (w912447 (algebraMap w450000 L)).1 (mem_algebraicClosure_iff'.1 x.2) O fun y => w035289 h y.2) w416359
    (not_le.1 fun n => l.not_ge (by rw [← hτ, map_pow]; exact one_le_pow_of_one_le' n m))
    (w943958 hT fun i => Subfield.subset_closure (by
      obtain rfl | n := eq_or_ne i i₀
      exacts [⟨X ^ m, by simp [hτ]⟩, ⟨C ⟨_, hk i n⟩, eval₂_C _ _⟩]))
    (ω := ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos w465394 m0) (w247127 ▸ isIntegral_one))⟩)
    fun e => zero_ne_one (α := L) (by rw [← w247127, show ω = 0 from congrArg Subtype.val e, zero_pow (mul_pos w465394 m0).ne'])
  replace w456038 : κ τ = ω * τ := w456038
  have w303567 : ∀ i, i ≠ i₀ → κ (T i) = T i := fun i n => w475049 ⟨_, hk i n⟩
  have w824431 : κ ω = ω := w475049 ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos w465394 m0) (w247127 ▸ isIntegral_one))⟩
  have w353047 : ∀ i, (κ ^ i) τ = ω ^ i * τ := fun i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ i ih =>
      rw [pow_succ', show (κ * κ ^ i) τ = κ ((κ ^ i) τ) from rfl, ih, map_mul, map_pow, w824431, w456038]
      ring
  refine ⟨κ, by rw [← hτ, ← pow_mul, map_pow, w456038, mul_pow, mul_comm m, w247127, one_mul], w303567, fun b hb => w643137 b (h.w455416 hb),
    fun b hb => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (κ ^ E)⁻¹ * ι := ⟨_, rfl⟩
  have q : ∀ b, g b = b ↔ ι b = (κ ^ E) b := fun b => hg ▸ (κ ^ E).symm_apply_eq
  have w118552 : g τ = τ := (q _).2 (by rw [w353047, hω, div_mul_cancel₀ _ w416359])
  have w674759 : ∀ i, g (T i) = T i := fun i => by
    obtain rfl | n := eq_or_ne i i₀
    exacts [by rw [← hτ, map_pow, w118552], (q _).2 (by rw [hι, w173725 (w303567 i n)])]
  refine (q b).1 (by_contra fun ne => ne ?_)
  have c0 := sub_ne_zero.2 ne
  obtain ⟨r, hr⟩ := hm (g b - b) (fin.mem_toFinset.2 (Set.mem_biUnion hb ⟨w107386 g w674759, rfl⟩)) c0
  have f := (w046667 (K := v436134 T) b).range_finite
  refine w199536 d.nat (hg ▸ mul_mem (inv_mem (pow_mem w643137 E)) (w069928 hF MvPolynomial.X_prime h fun a i => w521514 a (w925199.2 i)))
    (u := τ ^ (r * k (g b - b))) (by rw [map_zpow₀, w118552]) (Nat.factorial_ne_zero _) (w443008 f.toFinset (fun i =>
      f.mem_toFinset.2 ⟨w107386 (g ^ i) fun n => w173725 (w674759 n) i, rfl⟩) le_rfl)
    ((pow_left_inj₀ zero_le zero_le (Nat.one_le_iff_ne_zero.1 (he _ c0).1)).1 ((he _ c0).2.2.trans ?_))
  change O.valuation (T i₀) ^ _ = _
  rw [← hτ, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hr]
  congr 1
  push_cast
  ring

end w581521.H.w328453
