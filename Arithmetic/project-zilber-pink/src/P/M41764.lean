import P.M83568

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
variable {n r : ℕ} {L : w148367 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : w295602 n ℝ}

theorem w072263 {e f : Fin r → w295602 n ℂ} {c : Fin r → ℂ} (t : w279396 L E A e f c) (cm : w296332 E) (w133764 : w661643 A ∧ 0 < r) (F : w890150 L E e f) {J : w295602 n ℝ} {μ : w509195 → Fin r → ℤ}
    (h : ∀ σ i, B L (v337716 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ w492572 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : w290982 L J E A ⊤, P.v359527 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have w504903 : ∀ x, x ∈ v015092 (⊤ : w508236 n) := fun x => w101330.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, w133764, fun i => ⟨t.e0 i, fun k => ⟨t.w470490 i k, t.w187845 i k⟩, t.w302158 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.w160708 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => w504903 _, fun _ _ => w504903 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => w555336 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.v785579]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W w247127 w187560 σ i j => (F σ).elim
    (fun p => w418082 w247127 w187560 (w073974 (t.w670427 cm p (w706950 i)) (w706950 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : v921748 E σ (.refl ℂ)
  · rcases v921748.v224196 cm p.symm with k | k
    · rw [((t.w470490 i).w059037 (t.w187845 i)).congr k]; exact t.v674267 i j
    · rw [((t.w470490 i).w059037 (t.w187845 i)).conj k, show S w391106 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.v156606 i, map_neg, LinearMap.neg_apply, t.v674267, neg_zero]
  · exact t.w067924 F p (w073974 (w706950 i) (w582439 i)) (w073974 (w706950 j) (w582439 j))
theorem w405583 {e f : Fin r → w295602 n ℂ} {c : Fin r → ℂ} (t : w279396 L E A e f c) (cm : w296332 E) {i : Fin r} (Ne : w685173 L (e i))
    (Nf : w685173 L (f i)) {x l : ℂ} (x1 : x ∈ E) (w838305 : star x = x) (l1 : l ∈ E) (w079641 : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ) (c' : Fin r → ℂ), (∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v)) ∧
      w279396 L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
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
  refine ⟨g, c', hg, ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => w015617 _ (t.w470490 j),
    fun j => w015617 _ (t.w187845 j), hc, fun a b => ?_, fun a b d => ?_⟩, w889255, fun v a => Set.mem_of_eq_of_mem (hg v) (w598701 w712775 (w187845 _) (w598701 w712775 (w470490 _) a)),
    fun v a => ?_, (hg _).trans (w362322 rfl hf hl (t.v273172 i)).2, fun σ z v a w617143 w020316 w209388 => ?_⟩
  · simp only [Function.comp, ← w889255, t.he, map_smul]
  · simp only [Function.comp, ← w889255, t.w160708 a b d, map_zero]
  · have : g _ ∈ w492572 L (g ∘ e) (g ∘ f) := w418082 (w430322 w889255 w712775) (fun j => ⟨w706950 j, w582439 j⟩)
      (w598701 w712775 (neg_mem (w470490 (x * l))) (w598701 w712775 (neg_mem (w187845 (c i * x))) a))
    rwa [hg, v072212 (Ne.smul _), v072212 (Nf.smul _)] at this
  · rw [hg, w383450, w383450, w389112 (by rw [w768669, map_smul, w020316, smul_zero]), w389112 (by rw [w768669, map_smul, w617143, smul_zero]), w209388,
      map_smul (X L _), map_smul (X L _)]
open Classical in
theorem w665427 (cm : w296332 E) (σ : w509195) {c x : ℂ} (w879939 : c ∈ E) (cr : star c = c) (x1 : x ∈ E) (w838305 : star x = x) (w862646 : 1 < (σ c).re * (σ x).re ^ 2)
    (w023185 : ∀ ρ, ¬ v921748 E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1) (T : Finset w509195) : ∃ l ∈ E, star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if v921748 E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  have rc := fun σ => w580222 cm σ w879939 cr
  have w949345 := fun σ => w580222 cm σ x1 w838305
  obtain ⟨l, l1, w079641, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem w879939 (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, w838305, cr], inv_mul_cancel₀ fun z =>
      w862646.ne (ofReal_injective (by push_cast; rw [rc, w949345, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨l, l1, w079641, hl, fun ρ _ ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, w949345, w580222 cm ρ l1 w079641]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ w879939 cr, ← p _ x1 w838305] at w862646
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (w023185 ρ p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
theorem w138370 (cm : w296332 E) (w513829 : J ∈ w715738 L) (P : w290982 L J E A ⊤) (F : P.v359527) (σ₀ : w509195) (i : Fin r) {x : ℂ} (x1 : x ∈ E)
    (w838305 : star x = x) (w862646 : 0 < (σ₀ (P.c i)).re → 1 < (σ₀ (P.c i)).re * (σ₀ x).re ^ 2)
    (w023185 : ∀ ρ, ¬ v921748 E ρ σ₀ → |(ρ (P.c i)).re * (ρ x).re ^ 2| < 1) {Q Q' : w295602 n ℂ → Prop} (q0 : ∀ j, Q (P.e j) ∧ Q (P.f j))
    (w087246 : ∀ v, Q v → Q' v ∧ Q' (X L ((P.c i * x) • P.f i) (X L ((x * (1 - P.c i * x ^ 2)⁻¹) • P.e i) v))) :
    ∃ J' ∈ v202846 L J, ∃ P' : w290982 L J' E A ⊤, P'.v359527 ∧ (∀ j, Q' (P'.e j) ∧ Q' (P'.f j)) ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ v921748 E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn w513829, P, F, fun j => ⟨(w087246 _ (q0 j).1).1, (w087246 _ (q0 j).2).1⟩, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, w507880, -, w742904, w321930, T, T1, w074002⟩ := w031609 cm
  have t := w881442 P
  replace F : w890150 L E P.e P.f := F
  have rc := fun σ => w580222 cm σ (t.w879939 i cm) (t.v054026 i)
  obtain ⟨m1, c1, -⟩ := w651658 cm P σ₀ i w513829 (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := w702451 cm P σ₀ i w513829 m1
  obtain ⟨l, l1, w079641, hl, xl⟩ := w665427 cm σ₀ (t.w879939 i cm) (t.v054026 i) x1 w838305 (w862646 c1) w023185 T
  rw [← eq_inv_of_mul_eq_one_left hl] at w087246
  have w949345 := fun σ => w580222 cm σ x1 w838305
  have w072722 := fun σ => w580222 cm σ l1 w079641
  obtain ⟨g, c', hg, t', w889255, w327204, w139606, w552813, w858857⟩ := w405583 t cm Ne Nf x1 w838305 l1 w079641 hl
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
  have k := w072263 t' cm P.w133764 (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (w706950 a) _ (w706950 b),
    F' σ p _ (w706950 a) _ (w582439 b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if v921748 E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (w139606 (w706950 j))) (w101330.2 fun _ => trivial)
  · obtain ⟨P', a, b, e1, e2⟩ := k
    exact ⟨y, w223984, P', a, fun j => by rw [e1, e2, Function.comp, Function.comp, hg, hg]; exact ⟨(w087246 _ (q0 j).1).2, (w087246 _ (q0 j).2).2⟩, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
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
end w581521.LT.A
