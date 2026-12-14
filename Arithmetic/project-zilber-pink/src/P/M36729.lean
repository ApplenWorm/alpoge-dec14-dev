import P.M32383
import P.M81170
import P.M45373
import P.M97263
import P.M02029
import P.M29557

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Complex Finset Lie
open W (w039537 w093127 v699051)
open w926680 (w871141 w373212 w697109 w651324 w524132 w472791)
open LT.A (w509195 w390467 w826265)
variable {n r : ℕ} {L : w148367 n} {J : w295602 n ℝ} {E : w559729} {A : Matrix (Fin r) (Fin r) ℤ}

theorem w540829 (P : w290982 L J E A ⊤) (w513829 : J ∈ w715738 L) (cm : w296332 E) (σ : w509195) : w301072 A (P.μ σ) := by
  rintro _ ⟨i, m, o, rfl⟩
  have w072722 := (LT.M.w369169.w072722 P cm σ).2
  have k : ∀ (w : LT.M.G L) (c : ℂ), ad L ℂ (v337716 J) *ᵥ w = (I * c) • w ↔ ⁅show LT.M.G L from (2 : ℂ) • v337716 J, w⁆ = (c * (2 * I)) • w :=
    fun w c => (smul_right_injective (w295602 n ℂ) (two_ne_zero' ℂ)).eq_iff.symm.trans (Eq.congr
      ((smul_mulVec _ _ _).symm.trans (congrArg (· *ᵥ w) (w581521.L.w758509 _ _).symm)) ((smul_smul _ _ _).trans (congrArg (· • w) (by ring))))
  obtain ⟨w, z, -, e⟩ : LT.M.w600207 (LT.M.G L) (show LT.M.G L from (2 : ℂ) • v337716 J) (P.μ σ i * (2 * I)) A (fun i => σ ∘ P.e i)
      (fun i => σ ∘ P.f i) (P.μ σ) (A i) m := by
    induction o with
    | z => exact ⟨_, Top.U.w369169.v164908 P σ i, fun j => (w072722.he i j).trans (by rw [zero_vecMul, sub_zero]; exact (Int.cast_smul_eq_zsmul ℂ (A i j) (σ ∘ P.e i)).symm),
        ((k _ _).1 (P.w375690 σ i)).trans (by simp)⟩
    | s m j _ ih => exact ih.s w072722 P.w133764.1.two (Top.U.w369169.v164908 P σ) (fun i => ⟨(k _ _).1 (P.w375690 σ i),
        neg_mul (P.μ σ i : ℂ) _ ▸ (k _ _).1 (mul_neg I (P.μ σ i : ℂ) ▸ LT.M.w369169.v229546 P cm σ i)⟩) j
  rw [← sub_mul, ← k, ← Int.cast_sub] at e
  rw [sub_dotProduct, single_dotProduct, one_mul]
  generalize P.μ σ i - m ⬝ᵥ P.μ σ = t at e
  change w295602 n ℂ at w
  replace e : ad L ℂ (v337716 J) *ᵥ w = (I * t) • w := e
  have b := congrArg (· *ᵥ w) (w581521.L.w178239 w513829)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at b
  have d : ((t * ((t - 1) * (t + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ z b - ((t : ℂ) ^ 3 * (I * I - 1) + t) * I_mul_I
  simp only [Int.cast_eq_zero, mul_eq_zero] at d
  exact abs_le.2 (by omega)
theorem w755921 (cm : w296332 E) : ∃ p : w509195 → Prop, ∀ σ τ : w509195, ((∀ x ∈ E, τ x = σ x) → (p τ ↔ p σ)) ∧
    ((∀ x ∈ E, τ x = star (σ x)) → (p τ ↔ ¬ p σ)) := by
  obtain ⟨a, m, z⟩ := cm.2.1
  refine ⟨fun σ => 0 < (σ a).im, fun σ τ => ⟨fun h => by simp only [h a m], fun h => ?_⟩⟩
  have : (σ a).im ≠ 0 := fun e => z (conj_eq_iff_im.1 (σ.injective ((cm.2.2 σ a m).2.trans (conj_eq_iff_im.2 e))))
  simp [h a m, this.le_iff_lt]
def w949345 (P : w290982 L J E A ⊤) (e : Fin r ≃ Fin r) : w290982 L J E (A.submatrix e e) ⊤ :=
  ⟨P.e ∘ e, P.f ∘ e, P.c ∘ e, fun σ => P.μ σ ∘ e, ⟨⟨fun i => P.w133764.1.two _, fun i j h => P.w133764.1.neg _ _ (e.injective.ne h),
    let ⟨d, a, b⟩ := P.w133764.1.pos; ⟨d ∘ e, fun i => a _, (congrArg PosDef (Matrix.ext fun i j => by simp)).mp (b.submatrix e.injective)⟩,
    fun S a b => Set.eq_univ_of_forall fun i => e.injective.mem_set_image.1 ((P.w133764.1.con (e '' S) (a.image e)
      (Set.forall_mem_image.2 fun i m => e.surjective.forall.2 fun j z => ⟨j, b i m j z, rfl⟩)).ge trivial)⟩, P.w133764.2⟩,
    fun i => P.mem _, fun i j => (P.rel _ _).imp_right fun h k => h (e.injective.ne k), fun σ i => P.w375690 σ _,
    fun σ i j => P.tor σ _ _, ⟨⟨P.gen.1.1, fun σ i => P.gen.1.2 σ _⟩, fun _ h => P.gen.2 ⟨h.1, fun σ =>
      e.surjective.forall.2 (h.2 σ)⟩⟩, fun W a b σ i j => P.w001567 W a (e.surjective.forall.2 b) σ _ _⟩
theorem w043798 (mv : w042696) (tb : w251936) {D : w063846} (a : v699051 D) (b : w472791 D) : ∃ J ∈ D.X, ∃ (E : w559729) (r : ℕ)
    (A : Matrix (Fin r) (Fin r) ℤ) (P : w290982 D.L J E A ⊤), w296332 E ∧ P.v359527 ∧ w189047 A (Set.range P.μ) := by
  classical
  obtain ⟨J, x, E, r, A, P, cm, F, w419095, r2⟩ := b
  have x' := connectedComponentIn_subset _ _ x
  have w379932 : D.X = v202846 D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := w755921 cm
  have w571971 : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.w391106, ((hp σ _).2 fun _ _ => rfl).2 h, w826265 P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.w653426 P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.w764984 _ _ J x').2.2.2.2.2.1 _ (w379932.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.w133764.1 w419095 r2 (Set.forall_mem_image.2 fun σ _ => w540829 P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, w571971 σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m⟩ := mv _ _ J x' E r _ (w949345 P e) cm (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (w464435 _ · _) (neg_neg _)).mp (Top.U.w480778 (h _ (w571971 σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, w826265 P k]
  refine ⟨J', w379932.ge y, E, r, _, P', cm, F', m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, w571971 σ k, (neg_neg _).symm⟩]
theorem w498094 {D : w063846} {m : ℕ} {ϱ : Fin D.n → w427199 m ℚ} {q : ℚ} (h : ∀ x, (w373212 ϱ x * w373212 ϱ x).trace = q * (x ⬝ᵥ w825663 D.L ℂ *ᵥ x))
    (v : w295602 D.n ℝ) : ((∑ k, v k • w093127 (ϱ k)) ^ 2).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := ofReal_injective (by
  rw [ofReal_mul, LT.A.w990561, ofReal_ratCast, ← h]
  simp [sq, trace, mul_apply, w373212, w871141, w093127, v337716, Matrix.sum_apply])

theorem w406923 : w672438 := by
  intro mv tb lv w645499 psi w145038 cut sub w824893 w045892 gen w317477 D w563522 w044916 w184345
  classical
  obtain ⟨J, w513829, E, r, A, P, cm, F, ϖ, s, col, I', β₀, π, t⟩ := w043798 mv tb w563522 w184345
  obtain ⟨p, hp⟩ := w755921 cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, w570428⟩ : ∃ n : w509195 → ℤ, (∀ σ τ : w509195, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ w938593 s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, w390467 P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, w826265 P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.w391106, w826265 P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  obtain ⟨η, hη, ρ, m, β, ϱ, ψ, a, z, M⟩ := w145038 D J E r A P ϖ s col n w513829 cm F t.ws n1
  have w236842 := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, w079641⟩ := lv r A ϖ s col E η P.μ t.ws hη w236842
  replace w645499 := w645499 r A ϖ s col E η P.μ t.ws hη w236842
  replace psi := psi r A ϖ s col E η P.μ t.ws hη w236842
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : w892880 s), w558391 J E h ν (v817012 A ϖ s col univ) ρ β ϱ ψ a z n →
      w022185 E h ν (v817012 A ϖ s col univ) K K' → ∀ i, w558391 J E h ν (v817012 A ϖ s col univ) (![ρ, w391106 ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (w824893 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', w456038, -, w303567, w824431⟩ := w645499 univ I' β₀ π t.w130284
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.w744206.1).2 _ _ K K' (fun i => (w079641 _ _ _ t.w130284 i (π i)).1) (w456038 _ subset_rfl) w303567 w563522 w044916 w184345
  have w618418 := two ρ β K K' M (w456038 _ subset_rfl)
  have ad : ∀ i, w691908 (![ρ, w391106 ρ K K'] i) (w514042 (w938593 s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (w824893 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (w618418 i)).2.1 (v424999 (w938593 s (I' i) (π i))) fun p q => by
    rw [v424999, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  obtain ⟨o, N₀, w314287, ho⟩ := t.pr
  have p1 := fun i => w045892 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (w618418 i) _ _ _ _ N₀ _ (w079641 _ _ _ t.w130284 i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (w570428 i) ((ho i).2 ▸ (w079641 _ _ _ t.w130284 i (π i)).2 o (ho i).1)
  obtain ⟨-, -, w087246, w105579, w358612, w862949, w343697⟩ := w824893 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (w456038 _ subset_rfl) (w824431 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.w825663
  have w966260 : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.w780557 o).imp fun _ => mem_filter.2)
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 w966260
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, w039537 (τ i) y = y → ∀ v ∈ D.pp y, w039537 (τ i) v = v →
      ((∑ k, v k • w093127 (ϱ k)) ^ 2 * w093127 (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 w780697 v w991243 u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 w780697).2 v w991243 u4), w498094 hq]
    push_cast
    ring⟩
  refine ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨c, ⟨⟨w087246, w105579, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, w513829, fun i => (c.inv i).2.2.2, c.tr⟩, w358612⟩, w862949,
    fun i => (p1 i).2.1, g2, fun i => ?_⟩, w343697, _, pr⟩
  have lv := (w079641 _ _ _ t.w130284 i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2, w624511, w886459, R⟩ := sub _ _ _ _ _ _ _ _ (w618418 i).w744206.1 _ _ _ lv (ad i) (c.inv i).1 (c.inv i).2.2.2 w044916
  obtain ⟨k, g, β', t1, t2⟩ := t.w857745 i
  obtain ⟨G, G', w456038, w475049, w303567, -⟩ := w645499 _ _ β' 0 t1
  obtain ⟨u1, w780697⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', w277002, w747348⟩ := w780697 _ _ G G' (fun j => (w079641 _ _ _ t1 j 0).1) (w456038 _ subset_rfl) w303567 s1.hom.1 w624511 w886459
  obtain ⟨U', un⟩ := psi _ _ _ g t2 (t1.sub 0).2
  have M' := two _ _ G G' (w618418 i) (w456038 _ (subset_univ _))
  have w681963 := he i
  generalize ![ρ, w391106 ρ K K'] i = ρ at M' R u1 w277002 w747348
  generalize ![β, K' * β] i = β at M' w681963
  have all : ∀ j, w254209 H J' E h ν (v817012 A ϖ s col (I' i)) (![ρ, w391106 ρ G G'] j ∘ₗ (w871141 φ).mulVecLin) ∧ w691908 (![ρ, w391106 ρ G G'] j ∘ₗ
      (w871141 φ).mulVecLin) (w514042 (w938593 s (univ.image g) 0)) (τ' j) ∧ w987681 (![β, G' * β] j) (v424999 (w938593 s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, w277002, w681963⟩, u1 G G' (w456038 _ subset_rfl), w747348, ?_⟩
    have w674330 := (w456038 _ subset_rfl).inv.1
    show G' * β * w871141 (e i) = v424999 (w938593 s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * w871141 (e i) = _ from w681963, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← w674330, ← mul_assoc, mul_assoc G', w475049 _ lv.w942729.2.2, ← mul_assoc,
      mul_eq_one_comm.1 w674330, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1, c', fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, w196975, v1, -, -, -, R''⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ (w079641 _ _ _ t1 j 0).1 b (c'.inv j).1 (c'.inv j).2.2.2 w624511
  obtain ⟨e', w247127, w187560, w850106⟩ := w317477 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) H H' φ (φ * φ') J' w196975 _ _ _ U' (e i) R' (by
    rwa [show w871141 (φ * φ') = w871141 φ * w871141 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1, w247127, w187560, s2.symm ▸ w850106⟩

end w581521.w441269
