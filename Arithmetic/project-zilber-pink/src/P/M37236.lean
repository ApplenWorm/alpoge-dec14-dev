module
public import P.M74850
public import P.M39319
public import P.M81204
public import P.M36440
public import P.M49111
public import P.M45846
public import P.M91076
public import P.M48174
public import P.M91798

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w140910

variable {p : ℕ} [Fact p.Prime]

def w062077 (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

structure w739071 (W : w630197 p) (n : ℕ) (v : ℤ) (w651553 w479881 : w131897 → ZMod (p ^ n)) (I₀ : Finset v642603)
    (L L' : w131897 → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : w131897 → ZMod (p ^ (n + 1))
  E₂ : w131897 → ZMod (p ^ (n + 1))
  R : w131897 → ρ
  R' : w131897 → ρ
  w405995 : w369767 fun o => (E₁ o, E₂ o, R o, R' o)
  w267359 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = w651553 o + (v : ZMod (p ^ n)) * w479881 o
  w106113 : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = w479881 o
  w793806 : w704569 L (w886509 I₀)
  w520181 : w704569 L' (w886509 I₀)
  w305471 : dist (w851296 W L) (w851296 W (v908891 E₁ R)) ≤ η
  w040689 : dist (w851296 W L') (w851296 W (v908891 (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  w273388 : dist (w851296 W (w886509 I₀)) (w851296 W fun o => (E₁ o, w479881 o, R o, R' o)) ≤ η

attribute [instance] w739071.fin w739071.dec

namespace w739071

variable {W : w630197 p} {n : ℕ} {v : ℤ} {w651553 w479881 : w131897 → ZMod (p ^ n)} {I₀ : Finset v642603} {L L' : w131897 → ℤ} {η : ℝ}
  (M : w739071 W n v w651553 w479881 I₀ L L' η)

def w719592 : w131897 → ZMod p × M.ρ := fun o => (w062077 p n (M.E₁ o), M.R o)

def w040413 : w131897 → ZMod p × M.ρ :=
  fun o => (w062077 p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

theorem w666349 : w369767 (fun o => ((w651553 o, w479881 o), M.w719592 o)) ∧ w369767 (fun o => ((w651553 o, w479881 o), M.w040413 o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  refine ⟨w222864 (v : ZMod (p ^ n)) M.w405995 M.w267359 M.w106113, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.w405995.comp (w546029 sh)
  refine w222864 ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.w106113
  rw [w790017, M.w267359, M.w106113]
  ring

variable [W.IsDense] {D : v873289 W} (S : w911996 D)

open w957514 w154282 in
theorem w501422 (hW : w356041) {ω : ℕ → ℝ → ℝ≥0} (hω : w849085 n ω) (w943045 : w369767 (v908891 w651553 w479881)) :
    (w255659 S n ω (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n ω w479881) ⊞₂ w851296 W (v908891 M.E₁ M.R) =
        (w255659 S n (w551851 ω n) (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n ω w479881) ⊞₂
          w851296 W M.w719592 ∧
      (w255659 S n ω (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n ω w479881) ⊞₂
          w851296 W (v908891 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (w255659 S n (w551851 ω n) (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n ω w479881) ⊞₂
          w851296 W M.w040413 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.w666349
  have w674330 : Indep (v908891 w651553 w479881) M.w719592 := w369767.v255836 h1
  have w399631 : Indep (v908891 w651553 w479881) M.w040413 := w369767.v255836 h2
  refine ⟨?_, ?_⟩
  · refine w121980 S hW hω (fun o => M.w267359 o) (w440379 w943045 _) ?_
    refine w674330.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (w651553 o + (v : ZMod (p ^ n)) * w479881 o, w479881 o) = (w651553 o' + (v : ZMod (p ^ n)) * w479881 o', w479881 o')
    rw [a, b]
  · have w418967 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o := by
      intro o
      rw [w667898, map_add, map_mul, map_natCast, ← w667898, ← w667898, M.w267359, M.w106113]
      push_cast
      ring
    refine w121980 S hW hω w418967 (w440379 w943045 _) ?_
    refine w399631.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o, w479881 o) = (w651553 o' + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o', w479881 o')
    rw [a, b]

def v049779 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (w255659 S (n + 1) (w957514.w536034 t lam e om n) M.E₁ ⊞₂ w255659 S (n + 1) (w957514.v799669 t lam e om n) M.E₂) ⊞₂
    w851296 W M.R

def w197390 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (w255659 S (n + 1) (w957514.w536034 t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      w255659 S (n + 1) (w957514.v799669 t lam e om n) M.E₂) ⊞₂ w851296 W M.R'

open w957514 in
theorem w678961 (hW : w356041) {t lam e w508236 : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : w464998 t lam e w508236 k i₀ n om) (w943045 : w369767 (v908891 w651553 w479881)) :
    mid (M.v049779 S t lam e om) (M.w197390 S t lam e om) =
      Cone.w372404 S n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • w851296 W (fun o => (M.E₁ o, w479881 o, M.R o, M.R' o)) := by
  exact w883580.w140910.w482288 S hW h w943045 M.w405995 M.w267359 M.w106113

open w957514 in
theorem w082615 {w009972 ϱ : ℝ} (hH : w355778 S n I₀ ![w651553, w479881] w009972 ϱ) (hW : w356041) {t lam e w508236 : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e w508236 k i₀ n om) (w041845 : w508236 + n ≤ ϱ) (w943045 : w369767 (v908891 w651553 w479881)) :
    w445844 I₀ (w009972 + 2 * η)
        ((w255659 S n om (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n om w479881) ⊞₂
          w851296 W (v908891 M.E₁ M.R)) ∧
      w445844 I₀ (w009972 + 2 * η)
        ((w255659 S n om (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n om w479881) ⊞₂
          w851296 W (v908891 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      w445844 I₀ (w009972 + 2 * η) (M.v049779 S t lam e om) ∧ w445844 I₀ (w009972 + 2 * η) (M.w197390 S t lam e om) := by
  have hη : 0 ≤ η := le_trans dist_nonneg M.w305471
  have hi₀ : i₀ ≤ n := by
    have := h.w917391
    have h2 : 0 < 1 / (2 * e) := by have := h.w126749; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hst : w849085 n om := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.w321324
    exact ⟨h₁, h₂, h₃, fun m hm => h₄ m (hi₀.trans hm)⟩
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.w856438 i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hA : w445844 I₀ w009972 (w255659 S n om (fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n om w479881) :=
    hH om om hst hst hb hb v
  have hA' : w445844 I₀ w009972
      (w255659 S n om (fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) ⊞₂ w255659 S n om w479881) :=
    hH om om hst hst hb hb (v + p)
  have w583871 : w369767 (v908891 (v908891 M.E₁ M.E₂) (v908891 M.R M.R')) :=
    M.w405995.comp (w546029 (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (v908891 M.E₁ M.E₂) (v908891 M.R M.R') := w369767.v255836 w583871
  have hU : w369767 (v908891 M.E₁ M.E₂) := w583871.v206528
  have hIR : Indep M.R (v908891 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm
  have w804784 : Indep M.R' (v908891 M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hU' : w369767 (v908891 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := w440379 hU _
  have w690766 : Indep M.R' (v908891 (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := by
    refine w804784.mono (fun _ _ h => h) (fun o o' h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o, M.E₂ o) = (M.E₁ o' + (p : ZMod (p ^ (n + 1))) * M.E₂ o', M.E₂ o')
    rw [h1, h2]
  have w532387 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o := by
    intro o
    rw [w790017, M.w267359, M.w106113]
    push_cast
    ring
  obtain ⟨-, -, w234599, haS⟩ := w431054 h
  have w729198 : 0 ≤ ϱ := by
    have := h.w856438 0 0
    have := (om 0 0).coe_nonneg
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a₀ : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then w536034 t lam e om n i μ - 1 else 0
  have ha₀ : w849085 n a₀ := by
    refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
    · by_cases hm : m < n
      · simp only [a₀, hm, ↓reduceIte]
        exact (haS.1 m).sub measurable_const
      · simp only [a₀, hm, ↓reduceIte]
        exact measurable_const
    · obtain ⟨B, hB⟩ := haS.2.1
      refine ⟨B, fun m μ => ?_⟩
      simp only [a₀]
      split_ifs
      · exact tsub_le_self.trans (hB m μ)
      · exact bot_le
    · simp only [a₀]
      split_ifs with h1 h2
      · exact tsub_le_tsub_right (haS.2.2.1 m μ) 1
      · exact absurd (by omega : m < n) h2
      · exact bot_le
      · exact le_rfl
    · funext μ
      simp [a₀, show ¬ m < n by omega]
  have w963259 : ∀ i, ∀ μ ∈ v383305 p, w536034 t lam e om n i μ = (a₀ + Cone.w398937 (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    rw [hW.1 p] at hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hy := w221917 h hμ0
    have hca := w720946 h hμ0 i
    simp only [Pi.add_apply, Cone.w398937, a₀]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      have w112245 : (1 : ℝ≥0) ≤ w536034 t lam e om n i μ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one, hca.2.2.2 hi.le]
        have h0 : (0 : ℝ) ≤ v519385 om μ i := (om i μ).coe_nonneg
        have hq := (w579144.w371635 hy i).1
        unfold w579144.a'
        linarith
      rw [tsub_add_cancel_of_le w112245]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [hca.2.2.2 le_rfl, NNReal.coe_one]
      have hz : v519385 om μ i = 0 := by simp [v519385, h.w321324.2.2.2 i hi₀]
      have hq : w579144.q e (v599770 t μ) (w353116 lam μ) (v519385 om μ) i i = 0 := by
        unfold w579144.q w579144.w927159
        rw [Finset.Ioo_self, Finset.sum_empty, (w579144.w636524 hy).2 i (by omega)]
        split_ifs <;> simp [hy.w851020.le]
      unfold w579144.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hb₀ : ∀ i μ, (a₀ i μ : ℝ) ≤ ϱ := by
    intro i μ
    simp only [a₀]
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := w221917 h hμ
        have hca := w720946 h hμ i
        have hq := w579144.w371635 hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ w729198
        unfold w579144.a'
        have := h.w856438 i μ
        have : v519385 om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [w957514.w536034, w957514.v512875, hμ, w729198]
    · simpa using w729198
  have hbc : ∀ i μ, (v799669 t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := w221917 h hμ
        have hca := w720946 h hμ i
        have hq := w579144.w371635 hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold w579144.c'
        have := h.w856438 i μ
        have : v519385 om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [w957514.v799669, w957514.v512875, hμ, w729198]
    · rw [w234599.2.2.2 i (not_lt.1 hi)]
      simpa using w729198
  refine ⟨((hA.box (w040383 M.w793806 M.w305471)).mono (by linarith)),
    ((hA'.box (w040383 M.w520181 M.w040689)).mono (by linarith)), ?_, ?_⟩
  · have heq := w662730 S hW (A := M.E₁) (B := M.E₂) (w608293 := M.R)
      (w024037 := fun o => w651553 o + (v : ZMod (p ^ n)) * w479881 o) (F₂ := w479881) ha₀ w234599 w963259 M.w267359 M.w106113 hU hIR
    unfold v049779
    rw [heq]
    exact ((hH a₀ (v799669 t lam e om n) ha₀ w234599 hb₀ hbc v).box (w040383 M.w793806 M.w305471)).mono (by linarith)
  · have heq := w662730 S hW (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) (B := M.E₂)
      (w608293 := M.R') (w024037 := fun o => w651553 o + ((v + p : ℤ) : ZMod (p ^ n)) * w479881 o) (F₂ := w479881) ha₀ w234599 w963259
      w532387 M.w106113 hU' w690766
    unfold w197390
    rw [heq]
    exact ((hH a₀ (v799669 t lam e om n) ha₀ w234599 hb₀ hbc (v + p)).box (w040383 M.w520181 M.w040689)).mono
      (by linarith)

end w739071

private theorem w575312 (H N' : ℕ) (v : ℤ) : w704569 (w932078 H N' v) (w886509 (w000129 H N')) := by
  intro ω ω' h
  have h₀ : ω (v558972 H 0) = ω' (v558972 H 0) := by
    simpa [w886509] using congrFun h ⟨v558972 H 0, by simp [w000129]⟩
  have h₁ : ω (v558972 N' 1) = ω' (v558972 N' 1) := by
    simpa [w886509] using congrFun h ⟨v558972 N' 1, by simp [w000129]⟩
  have h₂ : ω (v558972 N' 2) = ω' (v558972 N' 2) := by
    simpa [w886509] using congrFun h ⟨v558972 N' 2, by simp [w000129]⟩
  simp only [w932078, w258373, w752671, w136914, v724479, h₀, h₁, h₂]

theorem w775264.w832019 {n H N' H' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (w573381 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (w837062 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {w651553 w479881 : w131897 → ZMod (p ^ n)} (w943045 : w369767 (v908891 w651553 w479881)) {τ : ℝ} (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : w775264 p n H N' v w651553 w479881 τ) (W : w630197 p) :
    Nonempty (w739071 W n v w651553 w479881 (w000129 H N') (w932078 H N' v) (w932078 H N' (v + p))
      (2 * w001460 τ (2 * Real.log (H * N') + 2))) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.w626059 hH hN hHp w573381 hv' w837062 hQ w943045 w242663 hτ₁ W
  exact ⟨{
    ρ := Fin (w910283 p n H N')
    E₁ := L.E₁
    E₂ := L.E₂
    R := L.R
    R' := L.R'
    w405995 := L.w405995
    w267359 := L.w267359
    w106113 := L.w106113
    w793806 := w575312 H N' v
    w520181 := w575312 H N' (v + p)
    w305471 := h₁
    w040689 := h₂
    w273388 := h₃ }⟩

end w883580
