import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M52004
import P.M62452
import P.M39144
import P.M57335
import P.M89814

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K.w196953

def w614456 {n : Type} (k : ℤ) : w811617 n →ₗ[ℚ] w811617 n := LinearMap.prodMap .id ((k : ℚ) • .id)

theorem w888693 {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem w135181 {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine w888693 this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem w441408 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (k : ℤ) (b : w529675 (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (k / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (w385834 Ω (v382633 (w614456 k (w837989 b)))) := by
  obtain ⟨c, c₀, hc⟩ := w054802 h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (w305819.mul_left _) fun l => w803615 (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := w443008 Ω (v382633 (w614456 k (w837989 b))))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine w888693 (s.hasSum.mul_left (ex (w040329 (v382633 (w614456 k (w837989 b))).1 ⬝ᵥ w443008 Ω (v382633 (w614456 k (w837989 b)))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← w340837, ← w340837]
  congr 1
  have e₁ : w040329 (v382633 (w614456 k (w837989 b))).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [w040329, v382633, w837989, w614456, div_eq_inv_mul, mul_assoc]
  have e₂ : w040329 (v382633 (w614456 k (w837989 b))).2 = (k * (r : ℂ)⁻¹) • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [w040329, v382633, w837989, w614456, div_eq_inv_mul, mul_assoc]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [w443008, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    w860235 h.1 u w, two_smul]
  field_simp
  ring

theorem w046993 {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (k : ℤ) (m : Fin l → w529675 (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (k / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, w385834 Ω (v382633 (w614456 k (w837989 (m j))))) := by
  refine w888693 ((w135181 fun j => w441408 z h k (m j)).tsum_fiberwise (v376252 m)) fun M => ?_
  have e : v376252 m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | v376252 m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, v376252 m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => v376252 m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (k / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f q => ?_
  rw [← (Finset.mem_filter.1 q).2, Finset.prod_mul_distrib, ← w087220, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (w384488 _), ih]
  · congr 2
    simp only [v376252, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem w534043 {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (k : ℤ) (c : ℂ) (D : ℕ) :
    w273579 (ex (k / r ^ 2)) D ⊤ fun b : w529675 (Fin g) r => w385834 Ω (v382633 (w614456 k (w837989 b))) / c := fun l _ x a => by
  have H : HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (k / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, w385834 Ω (v382633 (w614456 k (w837989 (m j))))) := by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (w046993 z h k m).mul_left (x m)
  have := H.unique (by simpa only [a _ le_top, zero_mul] using hasSum_zero)
  simp only [Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w524735 (z : r ≠ 0) {a : w811617 (Fin g)} (h : r • a ∈ w829584 _) :
    ∃ b : w529675 (Fin g) r, a - w837989 b ∈ w829584 _ := by
  have := NeZero.mk z
  obtain ⟨l, e⟩ := w663529.w230604.1 h
  obtain ⟨b, hb⟩ := w561525.v040221 (m := r) l
  obtain ⟨l', e'⟩ := hb 0
  rw [show w561525.up (0 : w529675 (Fin g) r) = 0 from rfl, zero_add, zero_add] at e'
  have w575353 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨b, w663529.w230604.2 ⟨l', Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩⟩
  · have := congrFun (congrArg Prod.fst e) i
    simp [e', w561525.up] at this
    simp only [w837989, Prod.fst_sub, Pi.sub_apply]
    field_simp
    linarith
  · have := congrFun (congrArg Prod.snd e) i
    simp [e', w561525.up] at this
    simp only [w837989, Prod.snd_sub, Pi.sub_apply]
    field_simp
    linarith

theorem w679007 (z : r ≠ 0) (b : w529675 (Fin g) r) : r • w837989 b ∈ w829584 _ := by
  have w575353 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine w663529.w230604.2 ⟨w561525.up b, ?_⟩
  ext i <;> simp [w837989, w561525.up] <;> field_simp

theorem w267192 {k t : ℤ} {n : ℕ} (h : k = 1 + n * t) {a : w811617 (Fin g)} (ha : n • a ∈ w829584 _) :
    w614456 k a - a ∈ w829584 _ := by
  obtain ⟨l, e⟩ := w663529.w230604.1 ha
  refine w663529.w230604.2 ⟨(0, t • l.2), Prod.ext (funext fun i => by simp [w614456]) (funext fun i => ?_)⟩
  have := congrFun (congrArg Prod.snd e) i
  simp at this
  simp [w614456, h, ← this]
  ring

theorem w869704 (k : ℤ) {a : w811617 (Fin g)} (ha : a ∈ w829584 _) : w614456 k a ∈ w829584 _ := by
  have := add_mem (w267192 (k := k) (n := 1) (t := k - 1) (by simp) (by simpa)) ha
  rwa [sub_add_cancel] at this

theorem w071180 (k : ℤ) (a b : w811617 (Fin g)) : w419095 (w614456 k a) (w614456 k b) = k * w419095 a b := by
  simp [w419095, w614456, mul_sub]

theorem w385779 {a b : w811617 (Fin g)} {m n : ℕ} (ha : m • a ∈ w829584 _) (hb : n • b ∈ w829584 _) :
    ∃ s : ℤ, m * n * w419095 a b = s := by
  obtain ⟨s, -, e, -⟩ := w663529.w901582 ha hb
  refine ⟨s, ?_⟩
  rw [← e]
  simp only [w419095, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem w594927 (s : w421579 Ω) (a : w811617 (Fin g)) : ∃ b, 2 • b ∈ w829584 _ ∧ w385834 Ω (v382633 (a + b)) ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.w937067 even_two two_ne_zero ((2 : ℝ)⁻¹ • v382633 a))
  refine ⟨w837989 b, w679007 two_ne_zero b, fun e => hb ?_⟩
  have : ((2 : ℕ) : ℝ) • (2 : ℝ)⁻¹ • v382633 a + v749107 b = v382633 (a + w837989 b) := by
    ext i <;> simp [v382633, v749107, w837989]
  simp only [w242173.K.v821038, v159054, this, e, mul_zero, Pi.zero_apply]

theorem w661341 (d : 2 ∣ r) (z : r ≠ 0) (s : w421579 Ω) {k t : ℤ} (h : k = 1 + (2 : ℕ) * t) :
    w313887 fun b : w529675 (Fin g) r => w385834 Ω (v382633 (w614456 k (w837989 b))) ≠ 0 := fun b => by
  obtain ⟨u, u₁, w188269⟩ := w594927 s (w614456 k (w837989 b))
  obtain ⟨b', e⟩ := w524735 z (a := w837989 b + u) (by
    obtain ⟨x, rfl⟩ := d
    rw [smul_add]
    refine add_mem (w679007 z b) ?_
    rw [mul_comm, mul_smul]
    exact nsmul_mem u₁ _)
  refine ⟨b', ?_, fun o => w188269 ?_⟩
  · convert sub_mem (nsmul_mem u₁ 2) (nsmul_mem e 4) using 1
    module
  · have := (w603196 s one_ne_zero).w443008 (w614456 k (w837989 b')) _ (sub_mem (w869704 k e) (w267192 h u₁))
    beta_reduce at this
    rw [o, mul_zero] at this
    rw [← this]
    congr 2
    simp only [map_sub, map_add]
    abel

end w357067.K.w196953

end
