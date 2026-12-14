import P.M80823
import P.M43923

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem w401746 (hM : M ≠ 0) (p : v697191 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → w529675 (Fin g) M → w529675 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.w033751 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| v697191.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (w529675 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem w089666 (hM : M ≠ 0) (s : v697191 g M) (b c : w529675 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖w855666 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.w033751 b) (by positivity), norm_eq_one_of_pow_eq_one (w864774 c) (by positivity)⟩

private theorem w921157 (hM : M ≠ 0) (s : v697191 g M) (h : w421579 Ω) (b : w529675 (Fin g) M) :
    ‖s.null Ω b‖ = ‖w385834 Ω (v749107 (s.map b))‖ := by
  rw [v697191.null, w360781 h.1, norm_mul, norm_mul, (w089666 hM s b b).1,
    (w089666 hM s b _).2, one_mul, one_mul]

private theorem w269196 (hM : M ≠ 0) (s : v697191 g M) (h : w421579 Ω) (f : Frame g M) :
    ‖s.v489398 Ω f‖ = ‖w283965 Ω fun i => v749107 (s.map (f i))‖ ^ 4 := by
  rw [v697191.v489398, w282201 h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (w089666 hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (w089666 hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem v016495 {s t : v697191 g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.w891620 Ω W)
    (ht : t.w891620 Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.v489398 W = c ^ (4 * w277345 g) • n • t.v489398 Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

private theorem w231286 (b : w529675 (Fin g) M) (t : Option (w574215 g)) :
    w787938 {ξ | w421579 (v348260 M ξ)} (M ^ 2 + 2 + 2 * g) fun ξ =>
      M ^ 2 * w769181 (v348260 M ξ) (v749107 b) t := by
  have key := w397289 (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => w356441 (v749107 b) l q.1.1 * w356441 (v749107 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact key.congr fun ξ _ => by simp only [w396817, mul_assoc, tsum_mul_left]
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (w877232 h.2 (v749107 b) []).of_norm
    | some q => simpa using (w877232 h.2 (v749107 b) [q.1.1, q.1.2]).of_norm

private theorem w454227 (hM : M ≠ 0) (b : w529675 (Fin g) M) : IsOfFinOrder (w855666 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, w864774 b⟩

private theorem w896610 (hM : M ≠ 0) (s : v697191 g M) (b : w529675 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.w033751 b⟩

private theorem w796285 (g : ℕ) : Fintype.card (Option (w574215 g)) = w188319 g := by
  rw [Fintype.card_option, w825767, w188319]

private theorem w455934 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem w839617 (hM : M ≠ 0) (s : v697191 g M) (b : w529675 (Fin g) M) :
    w787938 {ξ | w421579 (v348260 M ξ)} (w683768 g M) fun ξ => s.null (v348260 M ξ) b := by
  refine ((((w048753 g M (s.map b) none).v319878 (w454227 hM (s.map b))).v319878
    (w896610 hM s b)).congr fun ξ hξ => ?_).mono (le_trans ?_
      (show (w188319 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold w683768; omega))
  · rw [v697191.null, w360781 hξ.1, w722466 hξ.1, Option.elim_none, one_mul]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem w400264 (hM : M ≠ 0) (s : v697191 g M) (f : Frame g M) :
    w787938 {ξ | w421579 (v348260 M ξ)} (w683768 g M) fun ξ =>
      (M ^ (8 * w188319 g) : ℕ) * s.v489398 (v348260 M ξ) f := by
  have w557112 := w787938.det (F := fun ξ => of fun i j => M ^ 2 * w769181 (v348260 M ξ) (v749107 (s.map (f i))) j)
    fun i j => w231286 (s.map (f i)) j
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => w896610 hM s _
  have h2 : IsOfFinOrder (∏ i, w855666 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => w454227 hM _
  refine ((((w557112.v319878 h2).v319878 h1).pow 4).congr fun ξ hξ => ?_).mono (le_trans ?_
    (show 4 * ((w188319 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (w188319 g).factorial) ≤ _ by
      unfold w683768; omega))
  · have e : (of fun i j => (M : ℂ) ^ 2 * w769181 (v348260 M ξ) (v749107 (s.map (f i))) j) =
        (M : ℂ) ^ 2 • of fun i j => w769181 (v348260 M ξ) (v749107 (s.map (f i))) j := rfl
    rw [e, det_smul, v697191.v489398, w282201 hξ, w283965, w796285]
    simp only [Function.comp]
    push_cast
    ring
  · rw [w796285]
    nlinarith [w455934 g, Nat.mul_le_mul_left (w188319 g) (w455934 g), Nat.zero_le (M ^ 2)]

private theorem w933442 (hM : M ≠ 0) (s : v697191 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : w034953 (1 / (4 * (g + 1).factorial : ℕ)) (v348260 M ξ)) :
    (∀ b, ‖s.null (v348260 M ξ) b‖ ≤ w683768 g M) ∧
      ∀ f, ‖(((M ^ (8 * w188319 g) : ℕ) : ℂ) • s.v489398 (v348260 M ξ)) f‖ ≤ w683768 g M := by
  have w669257 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.v458770 (by positivity)
  generalize v348260 M ξ = Ω at h k ⊢
  have w236842 : ∀ a t, ‖w769181 Ω a t‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := fun a t =>
    (w351552 w669257 h a t).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have le : M ^ (8 * w188319 g) * ((w188319 g).factorial *
      (12 ^ (4 * (g + 1).factorial * g)) ^ w188319 g) ^ 4 ≤ w683768 g M := by
    unfold w683768
    omega
  have w575353 : w188319 g ≠ 0 := Nat.succ_ne_zero _
  generalize 12 ^ (4 * (g + 1).factorial * g) = C at w236842 le
  generalize w683768 g M = A at le ⊢
  refine ⟨fun b => ?_, fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
  · rw [w921157 hM _ k, ← w279448 k.1]
    exact (w236842 _ _).trans (Nat.cast_le.2 (le_trans ((((Nat.le_self_pow w575353 C).trans
      (Nat.le_mul_of_pos_left _ (w188319 g).factorial_pos)).trans (Nat.le_self_pow four_ne_zero _)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hM.bot_lt _))) le))
  · rw [Pi.smul_apply, norm_smul, w269196 hM _ k, Complex.norm_natCast]
    have d : ‖w283965 Ω fun i => v749107 (s.map (f i))‖ ≤ ((w188319 g).factorial * C ^ w188319 g : ℕ) :=
      (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => w236842 _ _).trans_eq (by
        rw [w796285, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rw [Nat.cast_mul, Nat.cast_pow _ 4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 4) (Nat.cast_nonneg _)

theorem w472120 (hL : w867733 g ≤ M) (h₂ : Even M) : ∃ (S : Type) (_ : Fintype S)
    (X : w056197 (Sym2 (Fin g)) (w529675 (Fin g) M) Unit (Frame g M) S (4 * w277345 g) 0),
      X.v686540 (w683768 g M) ∧ (∀ χ, w134742 χ → X.w155511 χ (Real.pi / (32 * (g + 1).factorial))) ∧
      X.w885911 (16 * Real.pi * w188319 g * g ^ 2 / M ^ 2) ∧ ∃ (s : S) (n : ℂ), ∀ Ω, w421579 Ω → ∃ ξ ∈ X.domain,
        X.base s ξ = w667951 M Ω ∧ X.fibre s ξ = 1 ∧ X.form s ξ = fun f => n * w593078 M Ω f ^ 4 := by
  have low := fun Ω => w878036 hL (Ω := Ω)
  replace hL : w493923 g ≤ M := le_trans (Nat.le_add_right _ _) hL
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  obtain ⟨fin, card⟩ := w401746 (g := g) hM v697191.v223920
  let := Fintype.ofFinite {s : v697191 g M // s.v223920}
  have w669257 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, v354052 Ω → w034953 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (w561484 g).w258963
  have two : (g + 1) ^ 2 ≤ w683768 g M :=
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (show (w188319 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold w683768; omega)
  have one : (1 : ℝ) ≤ w683768 g M := Nat.one_le_cast.2 (le_trans (Nat.one_le_pow _ _ g.succ_pos) two)
  have unit : ∀ B, w787938 {ξ | w421579 (v348260 M ξ)} B fun ξ => w759223 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 := fun B =>
    ((w787938.const IsOfFinOrder.one).congr fun ξ _ => by simp [w759223]).mono B.zero_le
  let X : w056197 (Sym2 (Fin g)) (w529675 (Fin g) M) Unit (Frame g M) {s : v697191 g M // s.v223920}
      (4 * w277345 g) 0 :=
    { domain := {ξ | w421579 (v348260 M ξ)}
      reduced := {ξ | v354052 (v348260 M ξ)}
      base := fun s ξ => s.1.null (v348260 M ξ)
      fibre := fun _ _ => 1
      form := fun s ξ => ((M ^ (8 * w188319 g) : ℕ) : ℂ) • s.1.v489398 (v348260 M ξ)
      denominator := 0
      size := fun ξ => w090844 (v348260 M ξ)
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => v354052.w499241 hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w102492 := fun s b => ⟨_, w839617 hM s.1 b⟩
      w158924 := fun _ _ => ⟨0, unit 0⟩
      w400264 := fun s f => ⟨_, (w400264 hM s.1 f).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := v016495 h₃ k₃ (M ^ (8 * w188319 g) : ℕ)
        exact ⟨w005195, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := w453894 h₁
        obtain ⟨t, k₃, k₄⟩ := w423476 hM h₂ h₁ k₂
        obtain ⟨w005195, rfl⟩ := w615091 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := v016495 h₃ k₄ (M ^ (8 * w188319 g) : ℕ)
        exact ⟨⟨t, k₃⟩, w005195, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), w683768 g M,
        {ξ | w034953 (1 / (4 * (g + 1).factorial : ℕ)) (v348260 M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => w034953.v458770 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift w669257 hB ht,
        fun s ξ hξ => ⟨(w933442 hM s.1 hξ).1, fun _ => norm_one.trans_le one,
          (w933442 hM s.1 hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := v354052.w801792 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨⟨a, hb.trans_eq (w921157 hM _ (v354052.w499241 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun t => ⟨_, w118076 hM (w256963 g t), fun ξ hξ => hξ.1.w499241,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      w232633 := fun s ξ hξ u _ v hd _ => by
        refine w526190 hM (v354052.w752385 hξ hL (w587005 v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := w089666 hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * w855666 (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * w855666 (s.1.map a))⁻¹
        simp only [v697191.null, w360781 (w587005 _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [w945310] using k }
  have c₂ : Fintype.card (w529675 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * w188319 g) :=
    Nat.pow_le_pow_right hM.bot_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sized : X.v686540 (w683768 g M) :=
    { card := ⟨(w455934 g).trans two, by unfold w683768; omega, Nat.one_le_cast.1 one, by
        rw [Fintype.card_fun, w796285, show Fintype.card (w935068 g M) = _ from c₂, ← pow_mul, w683768]
        omega, by rw [← Nat.card_eq_fintype_card, w683768]; omega⟩
      degree := by simp [X]
      base := fun s a => w839617 hM s.1 a
      fibre := fun _ _ => unit _
      form := fun s f => (w400264 hM s.1 f).congr fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift w669257 (le_trans (by unfold w683768; omega) hB) ht
        exact ⟨w034953.v458770 (by positivity) k, fun s => ⟨(w933442 hM s.1 k).1,
          fun _ => norm_one.trans_le one, (w933442 hM s.1 k).2⟩⟩ }
  obtain ⟨s, s₁, s₂⟩ := v697191.w280352 (g := g) (M := M)
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨(1 / 2 * (1 / M ^ 2) ^ w188319 g) ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, (M ^ (8 * w188319 g) : ℕ), fun Ω w976298 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.w537560 χ hχ (v422919 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (w921157 hM _ (v354052.w499241 hξ) _).trans_le (v354052.w233724 hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ * Real.exp (-(_ * w090844 (v348260 M ξ))) ≤ ‖((M ^ (8 * w188319 g) : ℕ) : ℂ) • t.1.v489398 (v348260 M ξ) f‖
    rw [norm_smul, w269196 hM _ (v354052.w499241 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (pow_pos hM.bot_lt _)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := w615091 hM w976298.1
    exact ⟨ξ, w976298, (s₂ _).1, rfl, congrArg (((M ^ (8 * w188319 g) : ℕ) : ℂ) • ·) (s₂ _).2⟩

end w595962
