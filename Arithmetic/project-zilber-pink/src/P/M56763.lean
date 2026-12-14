import P.M43876
import P.M23888

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix w581521.L w581521.w926680 w581521.w926680.A
open NormedSpace (exp)
open W (v699051 w409063 w093127 w039537 w921278)
open w964983.P (w350410)
open w810138 (v460876 toR w163463 w238469)

variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : w295602 D.n ℝ} {l l' : w427199 D.n ℚ} {g : ℕ}
theorem w277042 {n : ℕ} {S : Submodule ℝ (w295602 n ℝ)} {A : w427199 n ℝ} {x : w295602 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ S) : A *ᵥ x ∈ S :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).1 fun f m => (w240050.w620167.w287158 A x f).unique (by
    simpa only [fun t => sub_eq_zero.1 ((map_sub f _ _).symm.trans ((Submodule.mem_dualAnnihilator f).1 m _ (h t)))]
      using hasDerivAt_const (0 : ℝ) (f x))
theorem w812365 (s : v699051 H) {U : w508236 H.n} (h : ∀ y ∈ H.X, ∀ x ∈ H.X, x - y ∈ w398963 U) (v : w295602 H.n ℚ) : v ∈ U :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun f m => w323419 f (fun u v => (Submodule.mem_dualAnnihilator f).1 m _
    ((top s (U := U.comap (ad H.L ℚ u).mulVecLin) fun y p => w034229.2 (w691207 (L := H.L) u ▸ w277042 fun t =>
      h y p _ (w758509 (L := H.L) t _ ▸ w421469 _ p))).ge (Submodule.mem_top (x := v)))) v
variable (s : w651324 D l' H φ z)
include s
theorem w340727 (f : w409063 D (w093127 l') ⊆ w409063 D (w093127 l)) : (∀ x, w093127 l *ᵥ w343542 φ *ᵥ x = w343542 φ *ᵥ x) ∧ w093127 l *ᵥ z = z := by
  have a : ∀ y ∈ H.X, w343542 l *ᵥ (w343542 φ *ᵥ y + z) = w343542 φ *ᵥ y + z := fun y m => (f (s.w373349.subset ⟨y, m, rfl⟩)).2
  have b : l * φ = φ := mulVec_injective (funext (w812365 s.hom.1 (U := LinearMap.eqLocus (l * φ).mulVecLin φ.mulVecLin) fun y p x r =>
    w990276.2 fun t => show (l * φ) *ᵥ _ = φ *ᵥ _ by
      rw [← w717446, ← w717446, w932100, ← mulVec_mulVec, mulVec_sub, ← add_sub_add_right_eq_sub _ _ z, mulVec_sub, a x r, a y p]))
  have c : ∀ x, w343542 l *ᵥ w343542 φ *ᵥ x = w343542 φ *ᵥ x := fun x => by rw [mulVec_mulVec, ← w932100, b]
  exact ⟨c, add_left_cancel (((congrArg (· + w343542 l *ᵥ z) (c _)).symm.trans (mulVec_add _ _ _).symm).trans (a _ w350410))⟩
theorem w708359 (i : D.v463352 D l') {v : w295602 D.n ℚ} (f : w093127 l' *ᵥ w729349 v = w729349 v) : ad D.L ℝ (w729349 v) *ᵥ z = 0 := by
  obtain ⟨q, q0, k⟩ := s.w825663
  have h := w850773 s k
  have a : ∀ y ∈ H.X, ad D.L ℝ (w729349 v) *ᵥ (w343542 φ *ᵥ y + z) ∈ w398963 (Submodule.map φ.mulVecLin ⊤) := fun y m => w277042 fun t => by
    have e : exp _ * w343542 l' = w343542 l' * exp _ := v136111 (w109292 _) (w102928 t (show ad D.L ℝ (w729349 v) * w343542 l' = w343542 l' * ad D.L ℝ (w729349 v) by
      rw [w381899 i.2.2, show w343542 l' *ᵥ w729349 v = _ from f]))
    obtain ⟨x, -, r⟩ := s.w373349.superset (show exp (t • ad D.L ℝ (w729349 v)) *ᵥ (w343542 φ *ᵥ y + z) ∈ w409063 D (w093127 l') from
      ⟨w758509 (L := D.L) t _ ▸ w421469 _ (h.mem y m), (w555077 e _).symm.trans (congrArg _ (s.w373349.subset ⟨y, m, rfl⟩).2)⟩)
    exact w211200 φ ▸ ⟨x - y, w889875, by rw [← r, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  have e : ∀ y, w343542 (ad D.L ℚ v * φ) *ᵥ y = ad D.L ℝ (w729349 v) *ᵥ w343542 φ *ᵥ y := fun y => by rw [w932100, w691207, mulVec_mulVec]
  have b := w034229.1 (w990276.2 fun t => w812365 s.hom.1 (U := (Submodule.map φ.mulVecLin ⊤).comap (ad D.L ℚ v * φ).mulVecLin)
    (fun y p x r => w034229.2 (by
      rw [e, mulVec_sub, ← add_sub_add_right_eq_sub _ _ z, mulVec_sub]; exact sub_mem (a x r) (a y p))) (t ∘ H.y₀))
  obtain ⟨u, -, r⟩ := (w211200 φ).le (sub_mem (a _ w350410) b)
  rw [e, mulVec_add, add_sub_cancel_left, mulVecLin_apply] at r
  rw [← r, eq_zero_of_vecMul_eq_zero (w084195 (R := ℝ) H.mem) (dotProduct_eq_zero (u ᵥ* _) fun x => ?_), mulVec_zero]
  refine (smul_eq_zero_iff_right (Rat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ?_
  rw [← dotProduct_mulVec, ← dotProduct_smul, ← smul_mulVec, ← h.w825663, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u,
    vecMul_transpose, r, w605519, neg_dotProduct, w519622, mulVec_mulVec x, h.w684624]
  simp
omit s
theorem w831248 (r : Fin D.n → v460876 g ℚ) (x : w295602 H.n ℝ) : v153280 H (fun k => ∑ i, φ i k • r i) x = v153280 D r (w343542 φ *ᵥ x) := Matrix.ext fun a b => by
  simp only [v153280, toR, w343542, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem w633628 {A : v460876 g ℤ} (h : w238469 (w163463 A)) : w238469 A ∧ ((w576462 A : ℤ) : ℝ) = -(w163463 A ^ 2).trace := by
  let f : v460876 g ℤ →+* v460876 g ℝ := (Int.castRingHom ℝ).mapMatrix
  have a : w238469 A := Matrix.map_injective (Int.cast_injective (α := ℝ)) (show f _ = f 0 by
    rw [map_add, map_mul, map_mul, map_zero, show f (J _ ℤ) = J _ ℝ from Matrix.map_J _ _]; exact h)
  refine ⟨a, ?_⟩
  rw [w576462, mul_assoc _ Aᵀ, eq_neg_of_add_eq_zero_left a, mul_neg, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, neg_mul, neg_neg,
    ← sq, show w163463 A ^ 2 = f (A ^ 2) from (map_pow f A 2).symm]
  simp [f, trace, -map_pow]
theorem w368667 (w : w264673) (w652651 : w047011) (w456816 : w335350) : w086133 := fun q' n g q => by
  obtain ⟨c₁, w456816⟩ := w456816 n
  obtain ⟨c₂, w130284⟩ := U.w219048 w w652651 n
  refine ⟨n * 2 + 1 + (2 * c₁ + 2) * c₂ + ⌈q'⌉₊, fun D l r τ B w807418 s d C l' H φ z f i _ dl S ⟨o, w012489, w802905, w128438⟩ k => ?_⟩
  have h := w850773 S k
  have fx : ∀ y ∈ H.X, w343542 φ *ᵥ y + z ∈ w409063 D (w093127 l') := fun y m => S.w373349.subset ⟨y, m, rfl⟩
  obtain ⟨⟨f1, f2⟩, w207706, w816711⟩ := w340727 S f, w340727 S subset_rfl
  choose e e0 e1 e2 using C.inv.2.2.2.1
  choose R hR using fun i a b => ((e2 i a b).trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))
  have w465394 : 0 < ∏ i, e i := Finset.prod_pos fun i _ => e0 i
  have w926895 : ∏ i, e i ≤ (B + 2) ^ n := (Finset.prod_le_pow_card _ _ (B + 2) fun i _ => (e1 i).trans (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by simpa using w807418))
  generalize ∏ i, e i = E at hR w465394 w926895
  replace hR : ∀ i a b, (E : ℚ) * r i a b = (R i a b * (r i a b).num : ℤ) := fun i a b => by
    rw [hR i a b]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  have w857491 : ∀ {a b}, a ≤ b → (B + 2) ^ a ≤ (B + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have w747348 : B ≤ (B + 2) ^ 1 := by simp
  obtain ⟨ζ, Z, w617143, w020316, w209388⟩ := C.w481399
  obtain ⟨y, w223984, y2, -⟩ := w456816 D B w807418 s d B l' _ i dl (fx _ w350410)
  obtain ⟨v, a, a1, a2⟩ := w130284 D B w807418 s d ((B + B + 2) ^ c₁ + B) ![l, l'] y (by positivity) (Fin.forall_fin_two.2
    ⟨⟨C.inv.1, w708367.w278755 C.inv.2.2.1 le_add_self, (f w223984).2⟩, i, w708367.w278755 dl le_add_self, w223984.2⟩) (w708367.w526998 y2 le_self_add)
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one] at a1 a2
  let ρ : w295602 D.n ℝ →ₗ[ℝ] v460876 g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
  have A1 : ∀ j, ∃ A : v460876 g ℤ, w163463 A = (E : ℝ) • ρ (w283547 (a j)) := fun j => ⟨of fun b c => ∑ i, a j i * (R i b c * (r i b c).num),
    Matrix.ext fun b c => by
      simp only [ρ, w163463, toR, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul,
        Finset.mul_sum, Int.cast_sum, Int.cast_mul (a j _)]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]; exact congrArg₂ _ (Rat.cast_intCast _).symm (by exact_mod_cast (hR i b c).symm)⟩
  choose A A1 using A1
  have cm : ∀ j u, w093127 l *ᵥ u = u → w093127 l' *ᵥ u = u → w163463 (A j) * ρ u = ρ u * w163463 (A j) := fun j u p p' => by
    have := (C.lie u _ p (a1 j).1.1.2).2
    rw [(a2 u ⟨p, p'⟩).1 j, show v153280 D r 0 = 0 from ρ.map_zero, sub_eq_zero] at this
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this.symm
  have w174531 : ∀ M N : v460876 g ℤ, w163463 M * w163463 N = w163463 N * w163463 M → M * N = N * M := fun M N e => Matrix.map_injective
    (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans (e.trans (Matrix.map_mul (f := Int.castRingHom ℝ)).symm))
  have w276667 : ∀ M ∈ Z, ∀ j, M * A j = A j * M := fun M m j => w174531 _ _ (by
    rw [A1, smul_mul_assoc, mul_smul_comm]; exact congrArg _ ((w020316 M m).2.2.2 _ (a1 j).1.1.2))
  have nn : ∀ y v, w770535 D (w343542 φ *ᵥ y + z) (w343542 φ *ᵥ v) = q' * w770535 H y v := fun y v => by
    rw [w770535, ← vecMul_transpose _ v, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec,
      show (w343542 φ)ᵀ * D.w569409 (w343542 φ *ᵥ y + z) * w343542 φ = _ from h.w814766 y, smul_mulVec, dotProduct_smul]; rfl
  refine ⟨⟨⟨by simp, rfl, by simp, fun y m => by simpa using m⟩, mul_one _, ⟨1, one_pos, w857491 (Nat.zero_le _), fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, fun k => ⟨E, w465394, w926895.trans (w857491 (by omega)), fun b c => ?_⟩, mul_pos C.inv.2.2.2.2 (w261572 S k)⟩,
    fun x x' _ _ => ?_, ⟨ζ + (2 : ℝ) • ρ z, Z ∪ Set.range A, add_mem (Submodule.span_mono (Set.image_mono Set.subset_union_left) w617143)
      (Submodule.smul_mem _ _ (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((a2 z ⟨f2, w816711⟩).2 fun j => w708359 S i (a1 j).1.2.1)))), ?_,
      fun y m => ⟨(w209388 _ (f (fx y m.1))).1, ?_⟩⟩, fun y m u _ => ⟨?_, fun t => ?_⟩⟩
  · obtain rfl : o = 1 := by omega
    rw [← Int.natCast_dvd_natCast, show (∑ i, φ i k • r i) b c = Rat.divInt (∑ i, (φ i k).num * (R i b c * (r i b c).num)) E by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast w465394.ne'), Matrix.sum_apply, Finset.sum_mul, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Int.cast_mul, ← hR, Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (w128438 i k))]; simp; ring]
    exact Rat.den_dvd _ _
  · simp only [w831248, ← w555077 (h.hom x)]
    exact C.lie _ _ (f1 x) (f1 x')
  · rintro _ ⟨j, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 w465394.ne' : (E : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨_, .inr ⟨j, rfl⟩,
      (A1 j).trans (ρ.map_smul _ _).symm⟩)
  · rintro M (m | ⟨j, rfl⟩)
    · exact ⟨(w020316 M m).1.trans (Nat.cast_le.2 (w747348.trans (w857491 (by omega)))), (w020316 M m).2.1, by
        rintro N (t | ⟨j, rfl⟩); exacts [(w020316 M m).2.2.1 N t, w276667 M m j], fun x _ => w831248 r x ▸ (w020316 M m).2.2.2 _ (f1 x)⟩
    obtain ⟨p1, p2⟩ := w633628 (A := A j) (by
      rw [A1, w238469, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add]
      exact smul_eq_zero_of_right _ (C.lie _ _ (a1 j).1.1.2 f2).1)
    refine ⟨Int.cast_le (R := ℝ).1 ?_, p1, ?_, fun x _ => w831248 r x ▸ cm j _ (f1 x) (w207706 x)⟩
    · have t := ((C.w033404 y (f w223984) _ (a1 j).1.1.2).2 ((a2 y ⟨(f w223984).2, w223984.2⟩).1 j)).trans (mul_le_mul_of_nonneg_left (a1 j).2 B.cast_nonneg)
      rw [p2, A1, smul_pow, trace_smul, ← smul_neg, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left t (sq_nonneg _)).trans ?_
      have u : (B + B + 2) ^ c₁ ≤ (B + 2) ^ (2 * c₁) := (Nat.pow_le_pow_left (by nlinarith) _).trans_eq (pow_mul _ 2 _).symm
      have : E ^ 2 * (B * (B + ((B + B + 2) ^ c₁ + B) + 2) ^ c₂) ≤ _ := (Nat.mul_le_mul (Nat.pow_le_pow_left w926895 2) (Nat.mul_le_mul w747348
        (Nat.pow_le_pow_left (show _ ≤ (B + 2) ^ (2 * c₁ + 2) by
          rw [pow_add]; nlinarith [Nat.le_mul_of_pos_right B (show 0 < (B + 2) ^ (2 * c₁) by positivity), Nat.one_le_pow (2 * c₁) (B + 2)
            (by omega), Nat.zero_le (B * B * (B + 2) ^ (2 * c₁))]) _))).trans
        ((le_of_eq (by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc])).trans (w857491 (Nat.le_add_right _ ⌈q'⌉₊)))
      exact_mod_cast this
    · rintro N (t | ⟨j', rfl⟩)
      exacts [(w276667 N t j).symm, w174531 _ _ (by rw [A1 j', mul_smul_comm, smul_mul_assoc, cm j _ (a1 j').1.1.2 (a1 j').1.2.2])]
  · rw [w831248]
    exact (w209388 _ (f (fx y m.1))).2.trans ((congrArg ((2 : ℝ) • · + ζ) (ρ.map_add _ _)).trans (by
      rw [smul_add, add_assoc, add_comm _ ζ]; rfl))
  · rintro ⟨u, rfl⟩
    rw [w831248, mulVecLin_apply, (C.w033404 _ (f (fx y m.1)) _ (f1 _)).1 ⟨_, w555077 (h.w215231 y) u⟩, nn, Rat.cast_mul, mul_assoc]
  · rw [w831248]
    refine ((C.w033404 _ (f (fx y m.1)) _ (f1 _)).2 (by rw [w555077 (h.w215231 y), t, mulVec_zero])).trans ?_
    rw [nn, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (show (q' : ℝ) ≤ (⌈q'⌉₊ : ℕ) by exact_mod_cast Nat.le_ceil q')
      B.cast_nonneg).trans ?_) (w708367.w842308 m.1 u)
    exact_mod_cast (Nat.mul_le_mul w747348 (w708367.w962675 _ B)).trans ((pow_add _ _ _).ge.trans (w857491 (by omega)))
end w581521.w569026.w544176
