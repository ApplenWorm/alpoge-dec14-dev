import P.M44565

set_option autoImplicit false
noncomputable section
namespace w581521.v977017
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K] [IsGalois L K] {R : Set (v921748 L)} {l : ℕ}

theorem w836718 {M : Type} [AddGroup M] {H : AddSubgroup M} {a b : M} (e : a = b) (m : b ∈ H) : a ∈ H := e ▸ m
variable (L) in
def w196953 (w : v921748 K) : Prop := ∀ g : Gal(K/L), w398963 g w = w → g = 1
theorem w361913 {w v : v921748 K} (h : w196953 L v) (e : w807418 L w = w807418 L v) : (∑ g : Gal(K/L), if w398963 g w = v then (1 : ℤ) else 0) = 1 := by
  obtain ⟨g, rfl⟩ := w902978 e.symm
  refine (Finset.sum_eq_single g⁻¹ (fun a _ n => if_neg fun z => n (eq_inv_of_mul_eq_one_right (h (g * a) z))) (by simp)).trans (if_pos ?_)
  exact congrArg (w398963 · v) (mul_inv_cancel g)
theorem w196953.w036286 {w : v921748 K} (h : w196953 L w) : w733712 (algebraMap L K) w := (v892529 (L := L) w).elim fun _ e => v977017.w036286 ((e w rfl).trans (w361913 h rfl))
omit [NumberField L] [NumberField K] [IsGalois L K] in
theorem all [FiniteDimensional L K] {σ : Gal(K/L)} (s : ∀ g, g ∈ Subgroup.zpowers σ) {P : Gal(K/L) → Prop} (a : P 1)
    (b : ∀ g, P g → P (σ * g)) (g : Gal(K/L)) : P g := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (s g)
  induction n with
  | zero => exact a
  | succ n ih => exact (congrArg P (pow_succ' σ n)).mpr (b _ ih)

def v549765 (R S : Set (v921748 L)) (Y T : AddSubgroup (w141995 L)) : AddSubgroup (w385141 L) where
  carrier := {d | ∃ z ∈ Y, ∃ x ∈ T, ∀ v ∉ R, d v = v121985 v z + if v ∈ S then 0 else v121985 v x}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨z, a, x, b, e⟩ ⟨z', a', x', b', e'⟩ => ⟨z + z', add_mem a a', x + x', add_mem b b', fun v m => by
    rw [Finsupp.add_apply, e v m, e' v m, map_add, map_add]; split_ifs <;> ring⟩
  neg_mem' := fun ⟨z, a, x, b, e⟩ => ⟨-z, neg_mem a, -x, neg_mem b, fun v m => by
    rw [Finsupp.neg_apply, e v m, map_neg, map_neg]; split_ifs <;> ring⟩

theorem w379032 [IsTotallyComplex L] (p : l.Prime) (d : finrank L K = l) (f : R.Finite) (r : ∀ w : v921748 K, w807418 L w ∉ R → w733712 (algebraMap L K) w) :
    ∃ (k : ℕ) (H : AddSubgroup (w385141 L)), (∀ z ∈ V R k, w269440 z ∈ H) ∧ (∀ v, l • .single v 1 ∈ H) ∧ (∀ v ∈ R, .single v 1 ∈ H) ∧
      (∀ w : v921748 K, w196953 L w → .single (w807418 L w) 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have := Fact.mk p
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have w093081 := isCyclic_of_prime_card c
  obtain ⟨σ, s⟩ := w093081.exists_generator
  obtain ⟨W, k, w247127, w187560, w850106, w392929⟩ := v807956 K f
  obtain ⟨A, a1, a2⟩ := w835813 L
  obtain ⟨B, w747348, w583709⟩ := w835813 K
  obtain ⟨S, s1, s2, w624511, w886459⟩ : ∃ S : Set (v921748 L), S.Finite ∧ R ⊆ S ∧ A ⊆ S ∧ B ⊆ w807418 L ⁻¹' S := ⟨R ∪ A ∪ w807418 L '' B,
    (f.union a1).union (w747348.image _), fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), fun w m => .inr ⟨w, m, rfl⟩⟩
  have w821985 := w850761 (algebraMap L K) s1
  let T : AddSubgroup (w141995 L) := U Sᶜ ⊔ (v558972 (K := K) L).range ⊔ (W ⊓ U (w807418 L ⁻¹' S)).comap (up K)
  let H := v549765 R S ((V (w807418 L ⁻¹' R) k).comap (up K)) T
  have n : ∀ (v : v921748 K) (n : ℤ), (∀ w, w807418 L w = w807418 L v → (∑ g : Gal(K/L), if w398963 g w = v then 1 else 0) = n) →
      Finsupp.single (w807418 L v) n ∈ H := fun v n h => by
    obtain ⟨y, e⟩ := w243900 w821985 (fun w => if w807418 L w ∈ R then 0 else Finsupp.single v 1 w) k
    obtain ⟨π, q⟩ := w583709 (.single v 1)
    refine ⟨v558972 L y, by rw [AddSubgroup.mem_comap, w555023]; exact sum_mem fun g _ => w087463 g fun w m => (e w (s2 m)).2 (if_pos m) w rfl, v558972 L (π - y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩), fun t m => ?_⟩
    obtain ⟨w, rfl⟩ := w761042 (algebraMap L K) t
    have : Finsupp.single (w807418 L v) n (w807418 L w) = ∑ g : Gal(K/L), Finsupp.single v (1 : ℤ) (w398963 g w) := by
      by_cases z : w807418 L w = w807418 L v
      · rw [z, Finsupp.single_eq_same, ← h w z]
        exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
      · rw [Finsupp.single_eq_of_ne z]
        exact (Finset.sum_eq_zero fun g _ => Finsupp.single_eq_of_ne fun q : w398963 g w = v => z (q ▸ (w611963 w g).symm)).symm
    rw [this, ← (r w m).2, ← (r w m).2]
    split_ifs with z
    · rw [add_zero, w378817]
      exact Finset.sum_congr rfl fun g _ => ((e _ (show w807418 L (w398963 g w) ∈ S from (w611963 w g).symm ▸ z)).1.trans
        (if_neg (by rwa [w611963]))).symm
    · rw [← map_add, ← map_add, ← map_add, add_sub_cancel, w378817]
      exact Finset.sum_congr rfl fun g _ => (q _ fun t => z (Set.mem_of_eq_of_mem (w611963 w g).symm (w886459 t))).symm
  have n1 := fun w (h : w196953 L w) => n w 1 fun _ => w361913 h
  refine ⟨k, H, fun z m => ⟨z, w802611 _ m, 0, zero_mem _, fun v _ => by simp [w534197]⟩, fun v => ?_, fun v m =>
    ⟨0, zero_mem _, 0, zero_mem _, fun t q => by simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem m q).symm]⟩, n1,
    not_forall.1 fun top => ?_⟩
  · obtain ⟨w, rfl⟩ := w761042 (algebraMap L K) v
    by_cases h : w196953 L w
    · exact nsmul_mem (n1 w h) l
    obtain ⟨g, e⟩ := not_forall.1 h
    have x := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 e).2) (P := fun a => w398963 a w = w) (w499298 w)
      fun a q => by rw [w485818, (Classical.not_imp.1 e).1, q]
    rw [Finsupp.smul_single, nsmul_one]
    refine n w l fun t q => ?_
    obtain ⟨a, rfl⟩ := w902978 q.symm
    simp only [x, if_true, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, c]
  have w504903 : ∀ x, x ∈ T := fun x => by
    obtain ⟨z, a, y, b, e⟩ := gen (H := H) (d := (w269440 x).filter (· ∉ S)) fun v _ => top v
    rw [show x = x - z - y + z + y by abel]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left fun v m => ?_))
      (AddSubgroup.mem_sup_right ⟨w247127 a, fun w m => (em (w807418 L w ∈ R)).elim (w658721 a w) fun q => (w371528 _ w z).2 ?_⟩)) b
    · have := e v fun q => m (s2 q)
      rw [Finsupp.filter_apply_pos (· ∉ S) _ m, if_neg (show v ∉ S from m), w534197] at this
      rw [map_sub, map_sub, this]; ring
    · have := e _ q
      rwa [Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 m), if_pos (show w807418 L w ∈ S from m), add_zero, eq_comm] at this
  let ρ := w687699 L K
  have fx : ∀ c : w141995 L, (ρ σ - 1) (up K c) = 0 := fun c => sub_eq_zero.2 (w931046 (σ.commutes _))
  have cyc : ∀ Y : AddSubgroup (w141995 K), (∀ g : Gal(K/L), ∀ x ∈ Y, v413562 g x ∈ Y) → ∀ x, v413562 σ x - x ∈ Y → ∀ g : Gal(K/L), v413562 g x - x ∈ Y :=
    fun Y a x b => all s (w836718 (sub_self x) (zero_mem Y)) fun g q => w836718
      (by rw [map_sub, sub_add_sub_cancel]; rfl) (add_mem (a σ _ q) b)
  have w398810 : ∀ (Y : Set (v921748 L)) x, v413562 σ x - x ∈ U (w807418 L ⁻¹' Y) → ∃ e : w385141 L, ∀ w, w807418 L w ∈ Y → w807418 L w ∉ R → v121985 w x = e (w807418 L w) :=
    fun Y x a => ⟨(w269440 (v558972 L x)).mapRange (· / l) (Int.zero_ediv _), fun w m q => by
      rw [Finsupp.mapRange_apply, w534197, ← (r w q).2, w555023, map_sum, Finset.sum_congr rfl fun g _ => sub_eq_zero.1
        ((map_sub _ _ _).symm.trans (cyc _ (fun g _ => w300715 g) x a g w m)), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, c, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 p.ne_zero)]⟩
  have nN : ∀ y, (∑ g, ρ g) y = up K (v558972 L y) := fun y => (AddMonoidHom.finsetSum_apply _ _ _).trans (w555023 y).symm
  have o := (orderOf_eq_card_of_forall_mem_zpowers s).trans c
  obtain ⟨e1, -, e2⟩ := w640532 w821985
  have le : V (w807418 L ⁻¹' S) k ≤ W ⊓ U (w807418 L ⁻¹' S) := le_inf ((w915289 (Set.preimage_mono s2) le_rfl).trans w247127) w658721
  have H1 : U (w807418 L ⁻¹' S)ᶜ ⊓ (∑ g, ρ g).ker ≤ (U (w807418 L ⁻¹' S)ᶜ).map (ρ σ - 1 : AddMonoid.End (w141995 K)) := fun x m => by
      have w066881 : (∑ g, ρ g) (-x) = 0 := by rw [map_neg, show (∑ g, ρ g) x = 0 from (AddSubgroup.mem_inf.1 m).2, neg_zero]
      rw [nN] at w066881
      obtain ⟨y, q⟩ := groupCohomology.exists_div_of_norm_eq_one s (x := u (-x)) ((algebraMap L K).injective
        ((congrArg u w066881).trans (map_one (algebraMap L K)).symm))
      obtain ⟨y, q⟩ : ∃ y : w141995 K, v413562 σ y - y = x := ⟨.ofMul y, by
        rw [← neg_inj, neg_sub]; exact w931046 ((w606517 (.ofMul y) (v413562 σ (.ofMul y))).trans q)⟩
      obtain ⟨e, t⟩ := w398810 Sᶜ y (w836718 q (AddSubgroup.mem_inf.1 m).1)
      obtain ⟨z, j⟩ := a2 e
      exact ⟨y - up K z, fun w v => by
        rw [map_sub, (r w fun i => v (s2 i)).2, j _ fun i => v (w624511 i), t w v fun i => v (s2 i), sub_self],
        show (ρ σ - 1) (y - up K z) = x by rw [map_sub, fx, sub_zero]; exact q⟩
  have H2 : ∀ x, (ρ σ - 1) x ∈ W ⊓ U (w807418 L ⁻¹' S) → ∃ e ∈ U (w807418 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker, ∃ y,
      x - e - (∑ g, ρ g) y ∈ W ⊓ U (w807418 L ⁻¹' S) := fun x m => by
      obtain ⟨z, q⟩ := w850106 x (cyc W w187560 x m.1)
      obtain ⟨e, t⟩ := w398810 S x m.2
      obtain ⟨y, j⟩ := w243900 s1 (fun v => if v ∈ R then 0 else e v - v121985 v z) k
      have w957165 := w802611 (algebraMap L K) (show y ∈ V R k from fun v i => (j v (s2 i)).2 (if_pos i) v rfl)
      obtain ⟨_, i, z₃, w514551, i0⟩ := AddSubgroup.mem_sup.1 (w504903 (z + y))
      obtain ⟨z₁, w674330, _, ⟨z₂, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 i
      refine ⟨up K z₁, ⟨fun w v => (w371528 _ w _).2 (w674330 _ v), fx z₁⟩, z₂, ?_⟩
      rw [nN, sub_sub, ← map_add, eq_sub_of_add_eq i0, map_sub, map_add,
        show x - (up K z + up K y - up K z₃) = up K z₃ - (up K z - x + up K y) by abel]
      refine sub_mem (AddSubgroup.mem_comap.1 w514551) ⟨W.add_mem q (w247127 w957165), fun w v => (em (w807418 L w ∈ R)).elim (w392929 (add_mem q (w247127 w957165)) w) fun i => ?_⟩
      rw [map_add, map_sub, (r w i).2, (r w i).2, t w v i, (j _ v).1, if_neg i]
      ring
  have key : finrank ℤ ↥(U (w807418 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (w807418 L ⁻¹' S))) ≤
      l * finrank ℤ ↥(U (w807418 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker ⊓ (W ⊓ U (w807418 L ⁻¹' S))) := v156560 p (D := ρ σ - 1) (N := ∑ g, ρ g) (E := U (w807418 L ⁻¹' S)ᶜ) (V := W ⊓ U (w807418 L ⁻¹' S)) (by
    rw [sub_add_cancel, ← IsCyclic.image_range_orderOf s, Finset.sum_image (by simpa using pow_injOn_Iio_orderOf), o]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _) (by
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => (map_mul ρ _ _).symm)
    (by rintro _ ⟨x, m, rfl⟩; exact AddSubgroup.sub_mem _ (w300715 (R := Sᶜ) σ m) m)
    (fun x m => AddSubgroup.mem_inf.2 ⟨sub_mem (w187560 σ x m.1) m.1, sub_mem (w300715 σ m.2) m.2⟩) H1 H2
    fun z => (e2 k).1 (Nat.eq_zero_of_zero_dvd (z ▸ AddSubgroup.index_dvd_of_le (sup_le_sup_left le _)))
  obtain ⟨u1, w780697⟩ := w293394 L
  obtain ⟨f1, f2⟩ := w384863 (H := U .univ) (up (L := L) K)
  have := (w358874 (inf_le_left : U (w807418 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (w807418 L ⁻¹' S)) ≤ _)).1
  have w456038 := ((e2 k).2.ge.trans (w358874 (inf_le_inf_left _ le)).2).trans (key.trans (Nat.mul_le_mul_left l ((w358874 (K := (U .univ).map (up K))
    fun x m => by
      obtain ⟨z, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (u x)).2 fun g => congrArg u (sub_eq_zero.1
        (cyc ⊥ (fun g x q => (congrArg _ q).trans (map_zero _)) x m.1.2 g))
      obtain ⟨y, rfl⟩ : ∃ y : w141995 L, up K y = x := ⟨mk z fun i => w004220 x (by rw [← q, i, map_zero]), w931046 q⟩
      refine ⟨y, fun v _ => ?_, rfl⟩
      obtain ⟨w, rfl⟩ := w761042 (algebraMap L K) v
      exact (w371528 _ w _).1 ((em _).elim (m.2.2 w) (m.1.1 w))).2.trans (Nat.le.intro f2))))
  have w475049 := (w293394 K).2 (isTotallyComplex_of_algebra L K)
  rw [← finrank_mul_finrank ℚ L K, d, ← w780697 ‹_›] at w475049
  nlinarith [p.two_le]

omit [IsGalois L K]
variable (l) in
abbrev v031281 : AddSubgroup (w141995 L) := (nsmulAddMonoidHom l).range
variable (l) in
def w467740 (a : w141995 L) (v : v921748 L) : Prop := ∃ c, w161593 v (u (a - l • c) - 1) < w161593 v l ^ l
theorem w794399 [IsTotallyComplex L] (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) {a : w141995 L} (n : a ∉ v031281 l) (f : R.Finite)
    (r : ∀ v ∉ R, w467740 l a v ∨ w161593 v l = 1 ∧ v121985 v a = 0) : ∃ (k : ℕ) (H : AddSubgroup (w385141 L)), V R k ⊔ v031281 l ≤ H.comap w269440 ∧
      (∀ d, l • d ∈ H) ∧ (∀ v, v ∈ R ∨ w467740 l a v → .single v 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have n' : ∀ b, b ^ l ≠ u a := fun b e => n ⟨mk b fun i => w004220 a (by rw [← e, i, zero_pow p.ne_zero]), w931046 ((w274853 _ _).trans e)⟩
  have i := X_pow_sub_C_irreducible_of_prime p n'
  have z' : (primitiveRoots l L).Nonempty := ⟨ζ, (mem_primitiveRoots p.pos).2 z⟩
  have := Fact.mk p
  obtain ⟨K, _, _, _, _, d, α, e⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (_ : IsGalois L K), finrank L K = l ∧
      ∃ α : K, α ^ l = algebraMap L K (u a) := ⟨(Polynomial.X ^ l - Polynomial.C (u a)).SplittingField, _, .of_module_finite L _, _,
    isGalois_of_isSplittingField_X_pow_sub_C z' i _, finrank_of_isSplittingField_X_pow_sub_C z' i _, _, rootOfSplitsXPowSubC_pow _ _⟩
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have α0 : α ≠ 0 := fun q => w004220 (up K a) (e.symm.trans (by rw [q, zero_pow p.ne_zero]))
  have η : ∀ g : Gal(K/L), (α / g α) ^ l = 1 ∧ (g ≠ 1 → α / g α ≠ 1) := fun g => ⟨by
    rw [div_pow, ← map_pow, e, g.commutes, div_self ((map_ne_zero _).2 (w004220 a))], fun q t => by
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) α).2 (all (fun _ => mem_zpowers_of_prime_card c q) rfl
      fun h j => (congrArg g j).trans (eq_of_div_eq_one t).symm)
    exact n' b ((algebraMap L K).injective ((map_pow _ _ _).trans e))⟩
  have sp : ∀ w : v921748 K, w467740 l a (w807418 L w) → w196953 L w := fun w ⟨b, q⟩ g t => by_contra fun j => by
    obtain ⟨m, m0, h, -⟩ := w279859 (algebraMap L K) w
    have q := pow_lt_pow_left₀ q zero_le' m0
    rw [← map_pow _ _ l, ← h, ← h, map_sub, map_one, w606517, map_div₀, ← e, w274853, map_pow, ← div_pow, map_pow, map_natCast, map_pow] at q
    obtain ⟨i, -, x, -⟩ := w022064 _ (z.map_of_injective (algebraMap L K).injective) p.pos q
    have w991681 : ∀ y, w161593 w (g y) = w161593 w y := fun y => ((w992461 w g).1 y).trans (congrArg (w161593 · y) t)
    have y := Valuation.map_sub_lt _ x ((w991681 _).trans_lt x)
    rw [map_sub g, map_pow g, g.commutes, sub_sub_sub_cancel_right, show ∀ s : L, α / algebraMap L K s - g (α / algebraMap L K s) =
      (α / g α - 1) * g (α / algebraMap L K s) from fun s => by
        rw [map_div₀, g.commutes, sub_mul, one_mul, div_mul_div_cancel₀ ((map_ne_zero g).2 α0)], map_mul, w991681,
      w319515 _ p.ne_zero (v863990 _ (q.trans_le (pow_le_one' (w336481 _ l) l))), mul_one] at y
    exact y.not_ge (w569478 _ p.ne_zero (η g).1 ((η g).2 j))
  obtain ⟨k, H, h1, h2, h3, h4, h5⟩ := w379032 p d f fun w m => (em (w196953 L w)).elim w196953.w036286 fun q => by
    obtain ⟨r1, r2⟩ := (r _ m).resolve_left fun j => q (sp w j)
    obtain ⟨g, t⟩ := not_forall.1 q
    have w991681 : ∀ (h : Gal(K/L)) y, w161593 w (h y) = w161593 w y := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 t).2)
      (fun _ => rfl) fun h j y => (((w992461 w g).1 _).trans (congrArg (w161593 · _) (Classical.not_imp.1 t).1)).trans (j y)
    have v1 := w319515 (w161593 w) p.ne_zero ((congrArg _ e).trans (w733495.1 ((w371528 _ w a).2 r2)))
    obtain ⟨π, o⟩ := w243900 (Set.finite_singleton w) 1 0
    obtain ⟨j, o'⟩ : ∃ j, ¬ w161593 w (algebraMap L K (Algebra.trace L K (u π / α ^ j))) < w161593 w (u π) := not_forall.1 fun x => by
      have := (w161593 w).map_sum_lt (s := Finset.range l) (f := fun j => algebraMap L K (Algebra.trace L K (u π / α ^ j)) * α ^ j)
        (w127435 (w004220 π)) fun j _ => by rw [map_mul, map_pow, v1, one_pow, mul_one]; exact x j
      simp only [trace_eq_sum_automorphisms, Finset.sum_mul, map_div₀, map_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow] at this
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun h _ y => by
        rw [← Finset.mul_sum, (mul_eq_zero.1 ((geom_sum_mul _ l).trans (sub_eq_zero.2 (η h).1))).resolve_right
          (sub_ne_zero.2 ((η h).2 y)), mul_zero]) (by simp)] at this
      obtain ⟨m, -, h, -⟩ := w279859 (algebraMap L K) w
      have := (congrArg _ (map_natCast _ l).symm).trans ((h l).trans ((congrArg (· ^ m) r1).trans (one_pow m)))
      simp_all
    have w538570 := (not_lt.1 o').antisymm (by
      rw [trace_eq_sum_automorphisms]
      exact Valuation.map_sum_le _ fun h _ => by rw [w991681, map_div₀, map_pow, v1, one_pow, div_one])
    exact w036286 (x := mk _ fun y => w127435 (w004220 π) (w538570.trans (by rw [y, map_zero, map_zero]))) (v323729.2 (w538570.symm.trans (v323729.1 (o w rfl).1)))
  have w911673 := fun d => gen (H := H.comap (nsmulAddMonoidHom l)) (d := d) fun v _ => h2 v
  refine ⟨k, H, sup_le h1 (by rintro _ ⟨x, rfl⟩; exact w836718 (H := H) (map_nsmul w269440 l x) (w911673 _)), w911673,
    fun v q => q.elim (h3 v) fun q => ?_, h5⟩
  obtain ⟨w, rfl⟩ := w761042 (algebraMap L K) v
  exact h4 w (sp w q)

end w581521.v977017
