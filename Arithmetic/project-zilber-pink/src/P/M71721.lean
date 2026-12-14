module
public import P.M37236
public import P.M53961
public import P.M78104

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w911996 D)

namespace w739071

variable {n : ℕ} {v : ℤ} {w651553 w479881 : w131897 → ZMod (p ^ n)} {I₀ : Finset v642603} {L L' : w131897 → ℤ} {η : ℝ}

open w010254

omit [W.IsDense] in
private theorem w835503 (w558391 : w739071 W n v w651553 w479881 I₀ L L' η) :
    w369767 (fun o => (((w558391.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((w558391.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (w479881 o, w062077 p n (w558391.E₁ o), w558391.R o, w558391.R' o)) := by
  have hU : w369767 (v908891 w558391.E₁ fun o => (w558391.E₂ o, w558391.R o, w558391.R' o)) := w558391.w405995
  obtain ⟨w400209, -, hind⟩ := w250976.1 hU
  have w286148 : w369767 (v908891 (fun o => (((w558391.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => w062077 p n (w558391.E₁ o)) :=
    w063112.w523873 w400209 (w498764 p n)
  obtain ⟨w573582, -, w098450⟩ := w250976.1 w286148
  have hY : Indep (fun o => (w558391.E₂ o, w558391.R o, w558391.R' o))
      (v908891 (fun o => (((w558391.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => w062077 p n (w558391.E₁ o)) :=
    hind.symm.mono (w063112.w656511 _) fun ω ω' h => by simp [v908891, h]
  have h3 := (Indep.v084743 hY w098450).2
  refine ⟨w573582, h3.mono (w063112.w656511 _) fun ω ω' h => ?_⟩
  simp only [v908891, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← w558391.w106113 ω, ← w558391.w106113 ω', h1]

private theorem w864362 (w558391 : w739071 W n v w651553 w479881 I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    (c : ZMod (p ^ n)) :
    w530770 (w851296 W fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)) (w255659 w886607 n a fun o => w651553 o + c * w479881 o) =
      v296260 p n a := by
  obtain ⟨w573582, hI⟩ := w835503 w558391
  set Z := fun o => (w479881 o, w062077 p n (w558391.E₁ o), w558391.R o, w558391.R' o) with w512847
  have w800729 := Indep.w381272 w573582 hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((w558391.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => w651553 o + c * w479881 o := by
    funext ω
    simp only [Equiv.coe_addRight, w512847, w558391.w267359 ω]
    ring
  rw [hL] at w800729
  have hF : w851296 W (fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)) =
      w851296 W (v908891 (fun o => w651553 o + c * w479881 o) Z) := by
    apply w715882
    · intro ω ω' h
      simp only [v908891, w512847, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : w651553 ω = w651553 ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((w558391.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((w558391.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [w558391.w267359, w558391.w267359, e1, h2]
      simp only [w067132 e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : w651553 ω = w651553 ω' := by
        have a1 := w558391.w267359 ω
        have a2 := w558391.w267359 ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [v908891, w512847, e1, h1, h2, h3, h4]
  rw [hF]
  exact w186632 w886607 ha w800729.1 w800729.2

private theorem w666507 (w558391 : w739071 W n v w651553 w479881 I₀ L L' η) (w943045 : w369767 (v908891 w651553 w479881))
    {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) :
    w530770 (w851296 W fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)) (w255659 w886607 n a w479881) = v296260 p n a := by
  have hU : w369767 (v908891 w558391.E₁ (v908891 w558391.E₂ fun o => (w558391.R o, w558391.R' o))) := w558391.w405995
  obtain ⟨-, hY, hind⟩ := w250976.1 hU
  obtain ⟨-, -, h2⟩ := w250976.1 hY
  have hI : Indep w479881 (v908891 w558391.E₁ fun o => (w558391.R o, w558391.R' o)) :=
    (Indep.v084743 hind h2).2.mono (fun ω ω' h => by rw [← w558391.w106113 ω, ← w558391.w106113 ω', h])
      (w063112.w656511 _)
  have hF : w851296 W (fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)) =
      w851296 W (v908891 w479881 (v908891 w558391.E₁ fun o => (w558391.R o, w558391.R' o))) := by
    apply w715882
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [v908891, h]
  rw [hF]
  exact w186632 w886607 ha (w250976.1 w943045).2.1 hI

theorem w252854 (w558391 : w739071 W n v w651553 w479881 I₀ L L' η) (hW : w356041) {t lam e w508236 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e w508236 k i₀ n om) (w943045 : w369767 (v908891 w651553 w479881)) :
    (w255659 w886607 n (w466947 t lam e om n) (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂
        w255659 w886607 n (v799669 t lam e om n) w479881) ⊞₂ w851296 W w558391.w719592 = w558391.v049779 w886607 t lam e om ∧
      (w255659 w886607 n (w466947 t lam e om n) (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂
        w255659 w886607 n (v799669 t lam e om n) w479881) ⊞₂ w851296 W w558391.w040413 = w558391.w197390 w886607 t lam e om := by
  obtain ⟨-, -, w234599, haS⟩ := w431054 h
  have hpos : ∀ μ ∈ v383305 p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.w917391
    have h2 : 0 < 1 / (2 * e) := by
      have := h.w126749
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have w350689 : ∀ i ≤ n, ∀ μ ∈ v383305 p, 1 ≤ w536034 t lam e om n i μ := fun i hi μ hμ => by
    have hc := (w720946 h (hpos μ hμ) i).2.2.2 hi
    have hy := w221917 h (hpos μ hμ)
    have hq := (w579144.w371635 hy i).1
    have hω := hy.w882158 i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [w579144.a']
    linarith
  have han : ∀ μ ∈ v383305 p, w536034 t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (w720946 h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := w221917 h (hpos μ hμ)
    have hT := (w579144.w636524 hy).2 n (Nat.sub_le n 1)
    have hk : w579144.w927159 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n = 0 := by
      unfold w579144.w927159
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.w851020.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [w579144.a', w579144.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.w052129 n hi₀]
    norm_num
  have w531711 : w369767 (v908891 w558391.E₁ (v908891 w558391.E₂ fun o => (w558391.R o, w558391.R' o))) := w558391.w405995
  obtain ⟨w400209, hY, -⟩ := w250976.1 w531711
  obtain ⟨w238992, -, -⟩ := w250976.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := w833467 w558391.w666349.1 (v : ZMod (p ^ n))
    exact w181632 w886607 hW haS w234599 w350689 han w400209 w238992 w558391.w267359 w558391.w106113 hU
  · have hU := w833467 w558391.w666349.2 ((v + p : ℤ) : ZMod (p ^ n))
    have w800729 := w369767.w381272 w531711 fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : w369767 fun o => w558391.E₁ o + (p : ZMod (p ^ (n + 1))) * w558391.E₂ o := by
      have := (w250976.1 w800729).1
      simpa only [v908891, Equiv.coe_addRight] using this
    have hr : ∀ o, (((w558391.E₁ o + (p : ZMod (p ^ (n + 1))) * w558391.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, w558391.w267359, w558391.w106113]
      push_cast
      ring
    exact w181632 w886607 hW haS w234599 w350689 han hF w238992 hr w558391.w106113 hU


theorem w544278 (w558391 : w739071 W n v w651553 w479881 I₀ L L' η) (hW : w356041) {t lam e w508236 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e w508236 k i₀ n om) (w943045 : w369767 (v908891 w651553 w479881)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : w508236 ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    v296260 p n (pS t lam e om n) + v296260 p n (w571447 t lam e om n) - 6 * η * M ^ 2 ≤
      w530770 (w851296 W (w886509 I₀)) (w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s') := by
  obtain ⟨hpS, w569101, -, -⟩ := w585337 h
  set X := fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o) with hX
  set y := w372404 w886607 n (pS t lam e om n) (w571447 t lam e om n) w651553 w479881 s' with hy
  have w046396 := w828581 (w851296 W X) (w255659 w886607 n (pS t lam e om n) (w339665 w651553 w479881 s'))
    (w255659 w886607 n (w571447 t lam e om n) (w734374 w651553 w479881 s'))
  have hA : w530770 (w851296 W X) (w255659 w886607 n (pS t lam e om n) (w339665 w651553 w479881 s')) = v296260 p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact w666507 w886607 w558391 w943045 hpS
    · exact w864362 w886607 w558391 hpS _
  have hB : w530770 (w851296 W X) (w255659 w886607 n (w571447 t lam e om n) (w734374 w651553 w479881 s')) = v296260 p n (w571447 t lam e om n) := by
    rcases s' with _ | s
    · have e0 : w651553 = fun o => w651553 o + (0 : ZMod (p ^ n)) * w479881 o := by
        funext o
        simp
      show w530770 (w851296 W X) (w255659 w886607 n (w571447 t lam e om n) w651553) = _
      have h0 := w864362 w886607 w558391 w569101 0
      rw [← e0] at h0
      exact h0
    · exact w666507 w886607 w558391 w943045 w569101
  have w178158 : v296260 p n (pS t lam e om n) + v296260 p n (w571447 t lam e om n) ≤ w530770 (w851296 W X) y := by
    rw [← hA, ← hB]
    exact w046396
  have w604278 : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (w571447 t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := w162517 h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : w225675 y ≤ 6 * M ^ 2 :=
    w669070 w886607 hW hM hn hnp hpS w569101 (fun i μ => (w604278 i μ).1) (fun i μ => (w604278 i μ).2)
      (w418397 (p := p) w943045 s').1
  have hd : dist (w851296 W X) (w851296 W (w886509 I₀)) ≤ η := by
    rw [dist_comm]
    exact w558391.w273388
  have hab := w366186 y (w851296 W X) (w851296 W (w886509 I₀))
  rw [w044525 y, w044525 y] at hab
  have w728137 : w225675 y * dist (w851296 W X) (w851296 W (w886509 I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [w728137, this, w178158]

theorem w280655 (w558391 : w739071 W n v w651553 w479881 I₀ L L' η) :
    w225675 (w851296 W w558391.w719592) ≤ w225675 (w851296 W (w886509 I₀)) + η ∧ w225675 (w851296 W w558391.w040413) ≤ w225675 (w851296 W (w886509 I₀)) + η := by
  set X : w131897 → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × w558391.ρ × w558391.ρ := fun o => (w558391.E₁ o, w479881 o, w558391.R o, w558391.R' o)
    with w836095
  have hX : Loc X := by
    refine Loc.w966344 w558391.w405995.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [w836095, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← w558391.w106113 ω, ← w558391.w106113 ω', h2]
  have hp2 : ∀ ω ω', w479881 ω = w479881 ω' →
      (p : ZMod (p ^ (n + 1))) * w558391.E₂ ω = (p : ZMod (p ^ (n + 1))) * w558391.E₂ ω' := by
    intro ω ω' h
    rw [← w558391.w106113 ω, ← w558391.w106113 ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (w558391.E₂ ω), ← ZMod.natCast_zmod_val (w558391.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : w131897 → Δ), w704569 Z X → w225675 (w851296 W Z) ≤ w225675 (w851296 W (w886509 I₀)) + η := by
    intro Δ Z w512847
    have w718250 : Loc Z := Loc.w966344 hX w512847
    have h1 : w225675 (w851296 W Z) ≤ w225675 (w851296 W X) := by
      have hsq : w225675 (w851296 W Z) ^ 2 ≤ w225675 (w851296 W X) ^ 2 := by
        rw [w761826 w718250, w761826 hX]
        exact w899499 hX w512847
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : w225675 (w851296 W X) ≤ w225675 (w851296 W (w886509 I₀)) + η := by
      have ht := dist_triangle (w851296 W X) (w851296 W (w886509 I₀)) 0
      have hn : dist (w851296 W X) (w851296 W (w886509 I₀)) ≤ η := by
        rw [dist_comm]
        exact w558391.w273388
      unfold w225675
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [w836095, Prod.mk.injEq] at h
    simp only [w739071.w719592, h.1, h.2.2.1]
  · simp only [w836095, Prod.mk.injEq] at h
    simp only [w739071.w040413, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end w739071

theorem w202505 {n : ℕ} (w651553 w479881 : w131897 → ZMod (p ^ n)) (v : ℤ) :
    w999350 w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) w479881 := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [v957874, Fin.sum_univ_two]
  · funext ω
    simp [v957874, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, w339665]
    simp only [w117678, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

theorem w281605 {n : ℕ} {w651553 w479881 : w131897 → ZMod (p ^ n)} (w943045 : w369767 (v908891 w651553 w479881)) {om : ℕ → ℝ → ℝ≥0}
    (hom : w849085 n om) (v : ℤ) :
    w255659 w886607 n om (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 w886607 n om w479881 =
      w255659 w886607 n om w651553 ⊞₂ w255659 w886607 n om w479881 := by
  have hs := w356145 w886607 hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) w943045
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * w651553 ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * w479881 ω) =
      fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end w883580
