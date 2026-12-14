import P.M59355

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
variable {n r : ℕ} {L : w148367 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : w295602 n ℝ}

theorem w580222 (cm : w296332 E) (σ : w509195) {a : ℂ} (m : a ∈ E) (s : star a = a) : ((σ a).re : ℂ) = σ a :=
  conj_eq_iff_re.1 ((cm.2.2 σ a m).2.symm.trans (congrArg σ s))
theorem w932162 {y z : w295602 n ℝ} (a : y ∈ v202846 L J) (b : z ∈ v202846 L y) : z ∈ v202846 L J := (connectedComponentIn_eq a).ge b

theorem w645499 {e f : Fin r → w295602 n ℂ} {c : Fin r → ℂ} (t : w279396 L E A e f c) (cm : w296332 E) {i : Fin r} (Ne : w685173 L (e i))
    (Nf : w685173 L (f i)) {x l : ℂ} (x1 : x ∈ E) (w838305 : star x = x) (l1 : l ∈ E) (w079641 : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ) (c' : Fin r → ℂ), w279396 L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ w492572 L e f, g v ∈ w492572 L e f) ∧ w492572 L e f ≤ w492572 L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : w509195) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.v229546, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have w889255 : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, w954561 (Ne.smul _), w954561 (Nf.smul _)]
  have w015617 : ∀ v, w231743 E v → w231743 E (g v) := fun v a =>
    by rw [hg]; exact w806799 ((t.w187845 i).smul (mul_mem (t.w879939 i cm) x1)) (w806799 ((t.w470490 i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, w685173 L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := v072212 (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S w391106 (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (w362322 rfl hf hl (t.v273172 i)).1⟩, w593734 rfl hf hl Nf (t.w160708 i j d) (t.v229546 j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), w383450, w383450, w768669, w768669, t.w302158, t.w302158, t.sf, w527429, w527429, star_mul', star_mul', w838305, w079641, t.v054026, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.v130047 i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have w470490 := fun a : ℂ => (w492572 L e f).smul_mem a (w706950 i)
  have w187845 := fun a : ℂ => (w492572 L e f).smul_mem a (w582439 i)
  refine ⟨g, c', ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => w015617 _ (t.w470490 j),
    fun j => w015617 _ (t.w187845 j), hc, fun a b => ?_, fun a b d => ?_⟩, w889255, fun v a => Set.mem_of_eq_of_mem (hg v) (w598701 w712775 (w187845 _) (w598701 w712775 (w470490 _) a)),
    fun v a => ?_, (hg _).trans (w362322 rfl hf hl (t.v273172 i)).2, fun σ z v a w617143 w020316 w209388 => ?_⟩
  · simp only [Function.comp, ← w889255, t.he, map_smul]
  · simp only [Function.comp, ← w889255, t.w160708 a b d, map_zero]
  · have : g _ ∈ w492572 L (g ∘ e) (g ∘ f) := w418082 (w430322 w889255 w712775) (fun j => ⟨w706950 j, w582439 j⟩)
      (w598701 w712775 (neg_mem (w470490 (x * l))) (w598701 w712775 (neg_mem (w187845 (c i * x))) a))
    rwa [hg, v072212 (Ne.smul _), v072212 (Nf.smul _)] at this
  · rw [hg, w383450, w383450, w389112 (by rw [w768669, map_smul, w020316, smul_zero]), w389112 (by rw [w768669, map_smul, w617143, smul_zero]), w209388,
      map_smul (X L _), map_smul (X L _)]

section
variable (cm : w296332 E) (P : w290982 L J E A ⊤) (σ : w509195) (i : Fin r)
theorem w944894 (j : Fin r) : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.e j)) = (A j i : ℂ) • S σ (P.e j) := by
  rw [← w474321, (w881442 P).he, w768669, map_intCast]
theorem w296595 : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.f i)) = -(2 : ℂ) • S σ (P.f i) := by
  rw [← w474321, (w881442 P).v229546, (w881442 P).two, w768669, map_neg, map_intCast]; simp
include cm
theorem w651658 {y : w295602 n ℝ} (hy : y ∈ w715738 L) (a : ∀ z ∈ w492572 L P.e P.f, B L (v337716 y) (S σ z) = B L (v337716 J) (S σ z)) (m : P.μ σ i ≠ 0) :
    (P.μ σ i : ℂ) ^ 2 = 1 ∧ 0 < (σ (P.c i)).re ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * (σ (P.c i)).re * q ^ 2 = 1 → ∃ y' ∈ v202846 L y,
      v337716 y' = v337716 y + (P.μ σ i * I / 2) • ((p - 1 : ℂ) • S σ (B L (P.e i) (P.f i)) -
        (2 * q : ℂ) • (S σ (P.e i) - ((σ (P.c i)).re : ℂ) • S σ (P.f i))) := by
  have t := w881442 P
  have rc := w580222 cm σ (t.w879939 i cm) (t.v054026 i)
  exact w586911 hy (w474321 σ (P.e i) (P.f i)).symm (by rw [w944894, t.two]; simp) (w296595 P σ i) (by rw [(t.w470490 i).w169351 cm, t.w302158, w768669, rc])
    (by rw [((t.w470490 i).w059037 (t.w187845 i)).w169351 cm, t.v156606, map_neg]) (by rw [a _ (w706950 i), w375690]) (by rw [a _ (w582439 i), w641150 P cm]) (w699584 (t.v750528 i))
    (fun z => (map_ne_zero σ).2 (t.v130047 i) (by rw [← rc, z, ofReal_zero])) m
theorem w702451 (w513829 : J ∈ w715738 L) (m1 : (P.μ σ i : ℂ) ^ 2 = 1) : w685173 L (P.e i) ∧ w685173 L (P.f i) := by
  have t := w881442 P
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans m1) with k | k
  · have a := (w420133 w513829 ((w641150 P cm σ i).trans (by rw [k, mul_one]))).w391106 σ.symm
    rw [w225435] at a
    have b := (a.w391106 w391106).smul (P.c i)
    rw [t.sf, smul_inv_smul₀ (t.v130047 i)] at b
    exact ⟨b, a⟩
  · have a := (w420133 w513829 ((w375690 P σ i).trans (by rw [k, mul_neg_one]))).w391106 σ.symm
    rw [w225435] at a
    have b := (a.w391106 w391106).smul (P.c i)⁻¹
    rw [t.w302158, inv_smul_smul₀ (t.v130047 i)] at b
    exact ⟨a, b⟩
open Classical in
theorem v477196 {c : ℂ} (w879939 : c ∈ E) (cr : star c = c) (c1 : 0 < (σ c).re) (T : Finset w509195) : ∃ x ∈ E, ∃ l ∈ E, star x = x ∧ star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if v921748 E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  obtain ⟨θ, w507880, -, w742904, w321930, -⟩ := w031609 cm
  have rc := fun σ => w580222 cm σ w879939 cr
  obtain ⟨x, x1, w838305, w862646, w023185⟩ : ∃ x ∈ E, star x = x ∧ 1 < (σ c).re * (σ x).re ^ 2 ∧
      ∀ ρ ∈ T, ¬ v921748 E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
    obtain ⟨s, q, a, b⟩ := w628094 T (fun σ => (σ θ).re) (fun σ => (σ c).re) (t₀ := (σ θ).re) c1
    have k : ∀ σ : w509195, (σ (s / (θ - q))).re = s / ((σ θ).re - q) := fun σ => by
      rw [map_div₀, map_sub, map_ratCast, map_ratCast, ← w580222 cm σ w507880 w742904]; norm_cast
    exact ⟨s / (θ - q), div_mem (SubfieldClass.ratCast_mem E s) (sub_mem w507880 (SubfieldClass.ratCast_mem E q)),
      by rw [star_div₀, star_sub, w742904, star_ratCast, star_ratCast], by rwa [k], fun ρ m p => by
        rw [k]; exact b ρ m fun z => p (w321930 _ _ (by rw [← w580222 cm ρ w507880 w742904, ← w580222 cm σ w507880 w742904, z]))⟩
  have w949345 := fun σ => w580222 cm σ x1 w838305
  obtain ⟨l, l1, w079641, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem w879939 (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, w838305, cr], inv_mul_cancel₀ fun z =>
      w862646.ne (ofReal_injective (by push_cast; rw [rc, w949345, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨x, x1, l, l1, w838305, w079641, hl, fun ρ m ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, w949345, w580222 cm ρ l1 w079641]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ w879939 cr, ← p _ x1 w838305] at w862646
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (w023185 ρ m p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
end

theorem v122109 (cm : w296332 E) (w513829 : J ∈ w715738 L) (P : w290982 L J E A ⊤) (F : P.v359527) (σ₀ : w509195) (i : Fin r) :
    ∃ J' ∈ v202846 L J, ∃ P' : w290982 L J' E A ⊤, P'.v359527 ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ v921748 E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn w513829, P, F, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, w507880, -, w742904, w321930, T, T1, w074002⟩ := w031609 cm
  have t := w881442 P
  replace F : w890150 L E P.e P.f := F
  have rc := fun σ => w580222 cm σ (t.w879939 i cm) (t.v054026 i)
  obtain ⟨m1, c1, -⟩ := w651658 cm P σ₀ i w513829 (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := w702451 cm P σ₀ i w513829 m1
  obtain ⟨x, x1, l, l1, w838305, w079641, hl, xl⟩ := v477196 cm σ₀ (t.w879939 i cm) (t.v054026 i) c1 T
  have w949345 := fun σ => w580222 cm σ x1 w838305
  have w072722 := fun σ => w580222 cm σ l1 w079641
  obtain ⟨g, c', t', w889255, w327204, w139606, w552813, w858857⟩ := w645499 t cm Ne Nf x1 w838305 l1 w079641 hl
  obtain ⟨ε, hε⟩ : ∃ ε : w509195 → ℝ, ∀ σ, ε σ = if v921748 E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : w509195 → w295602 n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := w073974 (L := L) (w706950 (e := P.e) (f := P.f) i) (w582439 i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ w492572 L P.e P.f, B L (v337716 J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (v337716 J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ v921748 E ρ σ := fun p => d (w074002 ρ (s k) σ m (p θ w507880 w742904) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.w067924 F p hW w, t.w067924 F p (w327204 _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ v202846 L J, v337716 y = v337716 J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn w513829, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, w223984, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, w223984, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (w651658 cm P σ i (connectedComponentIn_subset _ _ w223984) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', w932162 w223984 a, b.trans ?_⟩
      push_cast
      simp only [w552813, map_sub, w768669, map_mul, map_one, map_ofNat, rc, w949345, w072722]
      module
  obtain ⟨y, w223984, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (v337716 y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if v921748 E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := w858857 σ (v337716 J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [w889255, w474321, map_smul, w768669, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (w327204 _ (w706950 j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, w944894, w296595, w375690, w641150 P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ v921748 E σ (.refl ℂ) → ∀ u ∈ w492572 L P.e P.f, ∀ v ∈ w492572 L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.w067924 F p (w327204 u a) (w327204 v b) :)
  have k := t'.mk' cm P.w133764 (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (w706950 a) _ (w706950 b),
    F' σ p _ (w706950 a) _ (w582439 b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if v921748 E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (w139606 (w706950 j))) (w101330.2 fun _ => trivial)
  · obtain ⟨P', a, b⟩ := k
    exact ⟨y, w223984, P', a, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := w321930 _ _ p
  have q : v921748 E ρ σ₀ ↔ v921748 E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.v224196 cm with k | k
  · rw [(t'.w470490 j).congr k, w390467 P k]; exact hd σ m j
  · rw [(t'.w470490 j).conj k, w826265 P k]
    refine (w787156 (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring

theorem v333374 (cm : w296332 E) (w513829 : J ∈ w715738 L) (P : w290982 L J E A ⊤) (F : P.v359527) (σ₀ : w509195) {μ : Fin r → ℤ} (w : w464435 A (P.μ σ₀) μ) :
    ∃ J' ∈ v202846 L J, ∃ P' : w290982 L J' E A ⊤, P'.v359527 ∧ P'.μ σ₀ = μ ∧ ∀ σ, ¬ v921748 E σ σ₀ → P'.μ σ = P.μ σ := by
  obtain ⟨m, o, rfl⟩ := w
  induction o with
  | z => exact ⟨J, mem_connectedComponentIn w513829, P, F, by simp, fun _ _ => rfl⟩
  | s m i _ ih =>
    obtain ⟨y, w223984, P', a, b, c⟩ := ih
    obtain ⟨z, w617143, P'', a', b', c'⟩ := v122109 cm (connectedComponentIn_subset _ _ w223984) P' a σ₀ i
    refine ⟨z, w932162 w223984 w617143, P'', a', funext fun j => ?_, fun σ p => (c' σ p).trans (c σ p)⟩
    rw [b', b, vecMul_transpose, mulVec_add, ← sub_sub]
    exact congrArg _ (dotProduct_single (A j) _ i).symm

theorem move : w042696 := fun n L J w513829 E r A P cm F μ w h => by
  classical
  obtain ⟨θ, w507880, -, w742904, w321930, T, T1, w074002⟩ := w031609 cm
  have ind : ∀ T' ⊆ T, ∃ y ∈ v202846 L J, ∃ P' : w290982 L y E A ⊤, P'.v359527 ∧ ∀ σ ∈ T, P'.μ σ = if σ ∈ T' then μ σ else P.μ σ :=
    fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn w513829, P, F, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, w223984, P', a, b⟩ := ih s
      obtain ⟨z, w617143, P'', a', b', c'⟩ := v333374 cm (connectedComponentIn_subset _ _ w223984) P' a σ (μ := μ σ)
        (by rw [b σ m, if_neg d]; exact w σ)
      refine ⟨z, w932162 w223984 w617143, P'', a', fun ρ k => ?_⟩
      obtain rfl | e := eq_or_ne ρ σ
      · rw [b', if_pos (Finset.mem_insert_self _ _)]
      · simp only [c' ρ fun p => e (w074002 ρ k σ m (p θ w507880 w742904)), b ρ k, Finset.mem_insert, e, false_or]
  obtain ⟨y, w223984, P', a, b⟩ := ind T subset_rfl
  refine ⟨y, w223984, P', a, funext fun ρ => ?_⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  rcases (w321930 _ _ p).v224196 cm with k | k
  · rw [w390467 P' k, b σ m, if_pos m]
    exact neg_injective ((h σ (σ.trans w391106) fun _ _ => rfl).symm.trans (h ρ _ fun u v => congrArg star (k u v).symm))
  · rw [w826265 P' k, b σ m, if_pos m, h σ ρ k]

end w581521.LT.A
