import P.M58905
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w841996
open Matrix Finset w314652 w765703 w820644 w896752 w581521.L
open w926680 (w871141 w770535)
open W (w039537 w093127)
open w692049 (w962158)
variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s} (κ : w886229 τ c₁ C C' q₁)
set_option maxHeartbeats 800000 in
theorem w347246 [w399838.T.Sc] (w537118 : w581521.w608183.T.w718370) (w582664 : w581521.w608183.T.w676976) (sc : w581521.w608183.T.w250134) (w894435 : w581521.w608183.T.w268837) (w159169 : w078328) (ex : w745613) (w672876 : w486235) : w581521.w608183.T.w830746 := by
  intro c c₁
  obtain ⟨a₁, w537118⟩ := w537118 c c₁
  obtain ⟨a₂, w582664⟩ := w582664 c c₁
  obtain ⟨a₃, sc⟩ := sc c c₁
  obtain ⟨cm, w894435⟩ := w894435 (c₁ + 1)
  refine ⟨a₁ + a₂ + a₃, fun C C' hC => ?_⟩
  obtain ⟨w488808, w537118⟩ := w537118 C C' (by omega)
  obtain ⟨w091031, w582664⟩ := w582664 C C' (by omega)
  obtain ⟨w484959, sc⟩ := sc C C' (by omega)
  obtain ⟨e₁, h₁⟩ : ∃ x, x = 1 + (C' + 2) + 1 := ⟨_, rfl⟩
  have w804072 := w399838.T.w588642.w309973 h₁.le
  refine ⟨(e₁ + cm + 1) * w488808 + (e₁ * w484959 + 1 + 1 + 1 + 1) * cm + ((1 + ((C' + 2) * 2 + 4)) * w091031 + 0 + 1),
    fun D D' i q s τ q₁ κ hf E Z r R R' r1 ⟨r2, w080042⟩ w641148 w512847 hr g hg => ?_⟩
  replace w537118 := w537118 D D' i q s τ q₁ κ hf
  replace w894435 := w894435 κ.D₁ (by have := κ.num.2.1; omega)
  obtain ⟨-, -, -, pp, w296076, -, -, -, ⟨w314287, -⟩, -⟩ := s.hy
  have q0 := κ.b.w910061.2.1
  have M0 := κ.g.pos.2.1
  have w465394 : 0 < E := let ⟨_, _, h, _⟩ := hg 0; (pow_pos pp.pos _).trans_le h
  have w486047 : 2 ≤ q₁ + E := by omega
  obtain ⟨P, hP⟩ : ∃ x, x = i.p ^ Nat.log i.p E * i.p' ^ Nat.log i.p' E := ⟨_, rfl⟩
  have P0 : 0 < P := hP ▸ mul_pos (pow_pos pp.pos _) (pow_pos w296076.pos _)
  have b₂ : q₁ ^ C' * P ≤ (q₁ + E) ^ (C' + 2) := by
    rw [pow_add, hP, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul ((Nat.pow_log_le_self _ w465394.ne').trans (by omega))
      ((Nat.pow_log_le_self _ w465394.ne').trans (by omega)))
  have b₁ : q₁ ≤ (q₁ + E) ^ 1 := by rw [pow_one]; omega
  have b₃ := h₁ ▸ w379915 w486047 b₁ b₂
  choose g₁ g1 g2 w731638 using fun a : w476069 κ.D₁.n => let ⟨x, y, hx, hy, h, d, e⟩ := hg (a⁻¹.1 * w622489 ℚ κ.b.ι)
    v475459 κ w159169 ex h (w970344 d ((mul_dvd_mul (pow_dvd_pow _ (Nat.le_log_of_pow_le pp.one_lt hx))
      (pow_dvd_pow _ (Nat.le_log_of_pow_le w296076.one_lt hy))).trans hP.symm.dvd) P0) e fun l h => ((Nat.Prime.dvd_mul l.2).1 (hP ▸ h)).elim
        (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _
  obtain ⟨A, hA⟩ : ∃ A : w476069 κ.D₁.n → w473129 κ.D₁.n → w476069 κ.D₁.n, ∀ a γ, A a γ = (g₁ a)⁻¹ * a * w858857 γ := ⟨_, fun _ _ => rfl⟩
  have lv := fun γ (m : γ ∈ κ.g.Γ) => (((w159169 κ.D₁).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ, m.1, rfl⟩
  have w377109 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, A a γ ∈ Q κ.D₁ := fun a m γ k => hA a γ ▸ mul_mem (mul_mem (inv_mem (g1 a)) (r2 m).1) (lv γ k).1
  have Ab : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : w682678, w488775 (w972854 l) ‖((P * κ.M : ℕ) : ℚ_[l])‖⁻¹ (w733344 l (A a γ)) := fun a m γ k l => by
    rw [hA, map_mul, map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv, ← mul_one (_ * _ : ℝ)]
    exact w267958 (w267958 ⟨(w731638 a l).1.2, (w731638 a l).1.1⟩ (((w159169 _).2.1 _ a M0).1.2 ((w672876 _ _ _ _ κ.g).2.1 a (r2 m)) l) (by positivity)
      (by positivity)) ((w492113 (norm_nonneg _)).1 ((lv γ k).2 l)).2.1 (by positivity) one_pos.le
  have w915164 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, ∀ l : w682678, ¬ l.1 ∣ i.p * i.p' → (w733344 l a)⁻¹ * w733344 l (A a γ) ∈ κ.g.K' l := fun a m γ k l o => by
    obtain ⟨x, x1, w838305⟩ := (r2 m).2 l
    simpa [hA, mul_assoc] using mul_mem (mul_mem (mul_mem (inv_mem w838305) (w228978 κ.g l x1 (inv_mem ((w731638 a l).2 o)))) w838305)
      (show w733344 l (w858857 γ) ∈ _ from Subgroup.mem_iInf.1 k.2 l)
  have w449211 : ∀ a ∈ R', ∀ γ ∈ κ.g.Γ, κ.w062698 (q₁ ^ C' * P) (A a γ) := fun a m γ k => ⟨w377109 a m γ k, by positivity, fun l => ⟨fun o =>
    w006661 (Ab a m γ k l) (by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_inv, mul_inv, mul_comm, w225675 l M0, Nat.cast_pow, norm_pow, w225675 l q0,
        inv_pow, inv_inv, inv_inv, ← pow_mul']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (v596482 l).le (w048228 κ o)) (by positivity)), fun o =>
    let ⟨x, x1, w838305⟩ := (r2 m).2 l; ⟨x, x1, by simpa [mul_assoc] using mul_mem w838305 (w915164 a m γ k l (τ.pl l o).1)⟩⟩⟩
  have w802905 := one_mem κ.g.Γ
  have pa : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, v840495 κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm → κ.w563048 (A a γ * (A a' 1)⁻¹).1 :=
    fun a m a' m' γ k h => w537118 _ cm _ _ (w449211 a m γ k) (w449211 a' m' 1 w802905) h (((v049081 (w379915 w486047 b₃ (w133489 w486047 cm)) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans_lt w641148)
  have w295574 : κ.x' ∈ κ.D₁.X := κ.b.w910061.2.2.1.2.2.2.1 _ s.w022064.2.1.pt.1.1
  have hom := fun a (m : a ∈ Q κ.D₁) => (((w159169 _).1 a m.1).2.1.1 m).2.2
  have w942729 : ∀ (Y : ℕ) (x : ℝ), Y ≤ Z → Z * x < 1 → Y * x < 1 := fun Y x h k => (le_total 0 x).elim (fun p =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) p).trans_lt k) fun p => (mul_nonpos_of_nonneg_of_nonpos Y.cast_nonneg p).trans_lt one_pos
  have nb : ∀ a ∈ R', ∀ a' ∈ R', ∀ γ ∈ κ.g.Γ, Z * w770535 _ (w039537 (A a 1)⁻¹.1 κ.x') (v089970 γ (w039537 (A a' 1)⁻¹.1 κ.x') - w039537 (A a 1)⁻¹.1 κ.x') < 1 →
      ∀ j ≤ c₁ + 1, v840495 κ.D₁ κ.x' ((A a γ * (A a' 1)⁻¹) ^ j) ≤ cm := fun a m a' m' γ k h =>
    (w894435 _ w295574 _ (hom _ (mul_mem (w377109 a m γ k) (inv_mem (w377109 a' m' 1 w802905))))).1 (by
      have := (w942729 1 _ ((Nat.one_le_pow _ _ (by omega)).trans w512847) h).le
      rwa [← w571486 (w377109 a m 1 w802905).1, w531089, Nat.cast_one, one_mul, show w039537 _ (_ - _) = w039537 _ _ - w039537 _ _ from mulVec_sub _ _ _,
        w531089, ← w562879, ← w528135, ← w528135, ← Units.val_mul, ← Units.val_mul, show A a 1 * w858857 γ = A a γ by simp [hA]] at this)
  obtain ⟨T, t1, t2, w823203⟩ := w094119 R' (fun a a' => ∃ γ ∈ κ.g.Γ, v840495 κ.D₁ κ.x' (A a γ * (A a' 1)⁻¹) ≤ cm) (fun a a' ⟨γ, k, h⟩ =>
    ⟨γ⁻¹, inv_mem k, by
      rwa [show A a' γ⁻¹ * (A a 1)⁻¹ = (A a γ * (A a' 1)⁻¹)⁻¹ by simp [hA, mul_assoc], v840495, inv_inv, mul_assoc (_ * _), trace_mul_comm,
        ← mul_assoc]⟩) (Δ := (2 * (P * κ.M * (P * κ.M)).divisors.card) ^ w091031) fun a' m' T w678029 h => by
    choose! γ w674276 w780643 using h
    refine Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard T).ge.trans ((w582664 D D' i q s τ q₁ κ _ (by positivity)).trans'
      (Set.encard_le_encard_of_injOn
      (f := fun a => w871141 (A a (γ a) * (A a' 1)⁻¹)⁻¹.1 * κ.b.J * i.e) (fun a m => ⟨_, mul_mem (w377109 a (w678029 m) _ (w674276 a m))
        (inv_mem (w377109 a' m' 1 w802905)), ((w159169 _).2.1 _ _ (by positivity)).1.1 fun l => ?_, pa a (w678029 m) a' m' _ (w674276 a m) (w780643 a m), rfl⟩)
      fun a m b k e => w080042 a (w678029 m) b (w678029 k) fun l hl => ?_)))
    · rw [map_mul, map_inv, Nat.cast_mul, norm_mul, mul_inv]
      exact w267958 (Ab a (w678029 m) _ (w674276 a m) l) ⟨(Ab a' m' 1 w802905 l).2, (Ab a' m' 1 w802905 l).1⟩ (by positivity) (by positivity)
    have o : ¬ l.1 ∣ i.p * i.p' := fun o => l.2.ne_one (Nat.eq_one_of_dvd_coprimes κ.num.2.2.2.1 ((κ.g.pos.2.2.2 l).1 hl) o)
    refine ⟨w733344 l (A b (γ b) * (A a (γ a))⁻¹), ((w159169 _).1 _ (mul_mem (w377109 b (w678029 k) _ (w674276 b k)) (inv_mem (w377109 a (w678029 m) _ (w674276 a m)))).1).1 l,
      w815050 κ ?_ l, (κ.g.lo l).w499190.1 (by
        simpa [mul_assoc] using mul_mem (w915164 b (w678029 k) _ (w674276 b k) l o) (inv_mem (w915164 a (w678029 m) _ (w674276 a m) l o)))⟩
    have := congrArg (w871141 (A b (γ b) * (A a' 1)⁻¹).1 * ·) e
    simp only [← Matrix.mul_assoc, ← w709852, ← Units.val_mul, mul_inv_cancel, Units.val_one, w395442, Matrix.one_mul] at this
    rwa [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at this
  have eq : ∀ a ∈ T, ∀ a' ∈ T, ∀ γ ∈ κ.g.Γ, _ → a = a' := fun a m a' m' γ k h =>
    w823203 a m a' m' ⟨γ, k, pow_one (A a γ * _) ▸ nb a (t1 m) a' (t1 m') γ k h 1 (by omega)⟩
  classical
  refine ⟨T.image fun a => w039537 (A a 1)⁻¹.1 κ.x', ?_, forall_mem_image.2 fun a m => ⟨(hom _ (inv_mem (w377109 a (t1 m) 1 w802905))).2 _ w295574,
    forall_mem_image.2 fun a' m' γ k h => ?_⟩, forall_mem_image.2 fun a m => ⟨_, mem_image_of_mem _ (r1 (t1 m)), by
      rw [Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, w528135, ← Units.val_mul, hA]; simp [w886229.x']⟩⟩
  · rw [card_image_of_injOn fun a m a' m' e => eq a m a' m' 1 w802905 (by
      rw [show w039537 (A a' 1)⁻¹.1 κ.x' = _ from e.symm]; simp [v089970, w770535])]
    have w744651 : 0 < i.N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 w314287.ne'⟩
    have u1 := Nat.le_mul_of_pos_right (q₁ + E) w744651
    have w780697 := w486047.trans u1
    refine Nat.le_of_mul_le_mul_right (hr.trans (t2.trans (Nat.mul_le_mul_left _ ((w379915 w780697 (v049081 (a := 1 + ((C' + 2) * 2 + 4)) ?_ _)
      (pow_zero _).ge).trans (Nat.pow_le_pow_right (by omega) (by omega)))))) (by positivity)
    have w269440 := mul_dvd_mul_left P (κ.num.2.2.2.2.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
      (w666935 _ _ fun l m => (τ.pl l m).2.2.1) 2)))
    have := w553196 i.N i.N
    rw [pow_add, pow_one, pow_add]
    refine Nat.mul_le_mul w780697 ((card_le_card (Nat.divisors_subset_of_dvd (n := (q₁ ^ C' * P) ^ 2 * (i.N * i.N * (i.N * i.N)))
      (by positivity) ((mul_dvd_mul w269440 w269440).trans (dvd_of_eq (by ring))))).trans ((w553196 _ _).trans (Nat.mul_le_mul
        ((Nat.card_divisors_le_self _).trans (v049081 (b₂.trans (Nat.pow_le_pow_left u1 _)) 2)) ((w553196 _ _).trans
          ((Nat.mul_le_mul this this).trans (le_trans (le_of_eq (by ring))
            (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) 4)))))))
  obtain rfl := eq a m a' m' γ k h
  have aQ := w377109 a (t1 m) 1 w802905
  obtain ⟨v, v1, v2, v3, w490815⟩ := (w894435 (w039537 (A a 1)⁻¹.1 κ.x') ((hom _ (inv_mem aQ)).2 _ w295574) _ (hom _ (lv γ k).1)).2 ((q₁ + q₁ ^ C' * P) ^ w484959) ⟨γ, k.1, rfl⟩ (by
    rw [w562879]
    exact_mod_cast w942729 _ _ (((v049081 (w379915 w486047 (w379915 w486047 (v049081 b₃ w484959) ((Nat.le_of_dvd q0 (Int.natAbs_dvd_natAbs.2
      κ.b.w910061.2.2.2.1)).trans b₁)) (w486047.trans_eq (pow_one _).symm)) cm).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans w512847) h)
  have ae := w954675.w819044 (show w954675 κ.D₁.L (A a 1).1 from aQ.1.1.1) (A a 1).mul_inv (w684624 v)
  refine ⟨Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((congrArg Units.val (w490815 (sc D D' i q s τ q₁ κ _ _ v _
    (w449211 a (t1 m) 1 w802905) rfl (v1.imp fun j e => by rw [ae, Units.conj_pow, e, mul_zero, zero_mul]) ?_ (by
      rw [← w571486 aQ.1, w531089] at v3
      rw [← w506176]; exact_mod_cast v3)))).trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)), rfl⟩
  rw [ae]
  refine Submodule.span_induction (p := fun X _ => κ.w563048 ((A a 1).1 * X * (A a 1)⁻¹.1)) ?_ (fun j _ b _ => by simp [w871141])
    (fun X Y _ _ p p' j o b u => ?_) (fun z X _ p j o b u => ?_) v2
  · rintro _ ⟨j, hj, rfl⟩
    have e : A a (γ ^ j) = A a 1 * w858857 γ ^ j := by simp [hA]
    have := pa a (t1 m) a (t1 m) _ (pow_mem k j) (by
      rw [e, ← conj_pow, show A a 1 * w858857 γ = A a γ by simp [hA]]; exact nb a (t1 m) a (t1 m) γ k h j hj)
    rwa [e] at this
  · rw [mul_add, add_mul, show w871141 (_ + _) = w871141 _ + w871141 _ from Matrix.map_add _ Rat.cast_add _ _, Matrix.mul_add, Matrix.add_mul,
      add_mulVec, p j o b u, p' j o b u, add_zero]
  · rw [mul_smul_comm, smul_mul_assoc, show w871141 (z • _) = (z : ℂ) • w871141 _ from ext fun _ _ => Rat.cast_mul _ _, Matrix.mul_smul,
      Matrix.smul_mul, smul_mulVec, p j o b u, smul_zero]
end w581521.w608183.w841996
