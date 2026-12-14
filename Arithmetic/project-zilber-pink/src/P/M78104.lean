module
public import P.M37236
public import P.M53961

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

namespace w010254

variable {n : ℕ} {w651553 w479881 : w131897 → ZMod (p ^ n)}

theorem w067132 {x y : ZMod (p ^ (n + 1))}
    (h1 : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n))) (h2 : w062077 p n x = w062077 p n y) :
    x = y := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  unfold w062077 at h2
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  have hlt : ∀ z : ZMod (p ^ (n + 1)), z.val / p ^ n < p := fun z => by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp n), mul_comm, ← pow_succ]
    exact ZMod.val_lt z
  rw [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at h2
  apply ZMod.val_injective
  rw [← Nat.mod_add_div x.val (p ^ n), ← Nat.mod_add_div y.val (p ^ n), h1, h2]

def w498764 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ (n + 1)) ≃ ZMod (p ^ n) × ZMod p :=
  Equiv.ofBijective (fun x => (((x.val : ℕ) : ZMod (p ^ n)), w062077 p n x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => w067132 (Prod.mk.inj h).1 (Prod.mk.inj h).2, by
        simp [ZMod.card, pow_succ]⟩)

omit [W.IsDense] in
theorem w345652 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 (n + 1) a) :
    w849085 n (fun i μ => if i < n then a i μ - 1 else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact (ha.1 m).sub measurable_const
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact le_trans tsub_le_self (hB m μ)
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact tsub_le_tsub_right (ha.2.2.1 m μ) 1
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem w718520 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 (n + 1) a) :
    w849085 n (fun i μ => if i < n then a i μ else 0) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases hm : m < n
    · simp only [hm, ↓reduceIte]
      exact ha.1 m
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · dsimp only
    split_ifs
    · exact hB m μ
    · exact zero_le
  · dsimp only
    split_ifs with h1 h2
    · exact ha.2.2.1 m μ
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_refl _
  · funext μ
    simp only [show ¬ m < n by omega, ↓reduceIte, Pi.zero_apply]

omit [W.IsDense] in
theorem w775368 (j : ℕ) : w849085 j (w398937 j 1) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [w398937]
    split_ifs
    · exact measurable_const
    · exact measurable_const
  · simp only [w398937]
    split_ifs <;> simp
  · simp only [w398937]
    split_ifs with h1 h2 <;> simp
    omega
  · simp only [w398937]
    simp only [show ¬ m < j by omega, ↓reduceIte]

omit [W.IsDense] in
theorem w833467 {Γ : Type} [Fintype Γ] {Z : w131897 → Γ} (hU : w369767 fun o => ((w651553 o, w479881 o), Z o))
    (c : ZMod (p ^ n)) : w369767 (v908891 (v908891 (fun o => w651553 o + c * w479881 o) w479881) Z) := by
  let e : (ZMod (p ^ n) × ZMod (p ^ n)) × Γ ≃ (ZMod (p ^ n) × ZMod (p ^ n)) × Γ :=
    { toFun := fun q => ((q.1.1 + c * q.1.2, q.1.2), q.2)
      invFun := fun q => ((q.1.1 - c * q.1.2, q.1.2), q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  exact w063112.w523873 hU e

theorem w181632 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 (n + 1) a) (hc : w849085 n c)
    (w350689 : ∀ i ≤ n, ∀ μ ∈ v383305 p, 1 ≤ a i μ) (han : ∀ μ ∈ v383305 p, a n μ ≤ 1)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ] {F₁ F₂ : w131897 → ZMod (p ^ (n + 1))} {Q : w131897 → ρ}
    {w024037 w166880 : w131897 → ZMod (p ^ n)} (hF₁ : w369767 F₁) (hF₂ : w369767 F₂)
    (hr₁ : ∀ o, (((F₁ o).val : ℕ) : ZMod (p ^ n)) = w024037 o) (hr₂ : ∀ o, (((F₂ o).val : ℕ) : ZMod (p ^ n)) = w166880 o)
    (hU : w369767 (v908891 (v908891 w024037 w166880) fun o => (w062077 p n (F₁ o), Q o))) :
    (w255659 w886607 n (fun i μ => if i < n then a i μ else 0) w024037 ⊞₂ w255659 w886607 n c w166880) ⊞₂
        w851296 W (fun o => (w062077 p n (F₁ o), Q o)) =
      (w255659 w886607 (n + 1) a F₁ ⊞₂ w255659 w886607 (n + 1) c F₂) ⊞₂ w851296 W Q := by
  set top : w131897 → ZMod p := fun o => w062077 p n (F₁ o) with htop
  obtain ⟨hLE, w336062, w418712⟩ := w250976.1 hU
  obtain ⟨w161208, w885934, w881118⟩ := w250976.1 hLE
  obtain ⟨w000959, w659561, w082438⟩ := w250976.1 (show w369767 (v908891 top Q) from w336062)
  have fL : w704569 w024037 (v908891 w024037 w166880) := fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    exact h.1
  have w214135 : w704569 w166880 (v908891 w024037 w166880) := fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    exact h.2
  have w298886 : w704569 top (v908891 top Q) := fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    exact h.1
  have w268104 : w704569 Q (v908891 top Q) := fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    exact h.2
  have w520289 : Indep (v908891 w024037 w166880) (v908891 top Q) := w418712
  have w420806 : Indep w024037 top := w520289.mono fL w298886
  have w246785 : Indep top (v908891 w024037 w166880) := w520289.symm.mono w298886 (w063112.w656511 _)
  set b : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then a i μ - 1 else 0 with w860044
  have hb : w849085 n b := w345652 ha
  have hb1 : w849085 (n + 1) b := ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (by omega)⟩
  have hA : w255659 w886607 (n + 1) a F₁ = w255659 w886607 n b w024037 ⊞₂ w851296 W F₁ := by
    rw [w530472 w886607 (b := b + w398937 (n + 1) 1) (fun i μ hμ => ?_), w890105 w886607 hb1 (w775368 _) hF₁,
      w206136 w886607 hW le_rfl hF₁, (w761562 w886607 hb (Nat.le_succ n) hF₁).2]
    · have e1 : v040221 p n ∘ F₁ = w024037 := funext fun o => hr₁ o
      have e2 : v040221 p (n + 1) ∘ F₁ = F₁ := funext fun o => w517652 _
      rw [e1, e2]
    · simp only [Pi.add_apply, w860044, w398937]
      rcases lt_trichotomy i n with hi | rfl | hi
      · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (w350689 i hi.le μ hμ)).symm
      · simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Pi.one_apply, zero_add]
        exact le_antisymm (han μ hμ) (w350689 _ le_rfl μ hμ)
      · simp only [show ¬ i < n by omega, show ¬ i < n + 1 by omega, ↓reduceIte, ha.2.2.2 i (by omega)]
        simp
  have hX : w255659 w886607 n (fun i μ => if i < n then a i μ else 0) w024037 = w255659 w886607 n b w024037 ⊞₂ w851296 W w024037 := by
    rw [w530472 w886607 (b := b + w398937 n 1) (fun i μ hμ => ?_), w890105 w886607 hb (w775368 _) w161208,
      w206136 w886607 hW le_rfl w161208]
    · have e2 : v040221 p n ∘ w024037 = w024037 := funext fun o => w517652 _
      rw [e2]
    · simp only [Pi.add_apply, w860044, w398937]
      by_cases hi : i < n
      · simp only [hi, ↓reduceIte, Pi.one_apply]
        exact (tsub_add_cancel_of_le (w350689 i hi.le μ hμ)).symm
      · simp only [hi, ↓reduceIte, Pi.zero_apply, add_zero]
  have hC : w255659 w886607 (n + 1) c F₂ = w255659 w886607 n c w166880 := by
    rw [(w761562 w886607 hc (Nat.le_succ n) hF₂).2]
    congr 1
    exact funext fun o => hr₂ o
  have hFE : w851296 W F₁ = w851296 W w024037 ⊞₂ w851296 W top := by
    rw [← (w878789 w420806).1]
    apply w715882
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h
      exact w067132 (by rw [hr₁, hr₁, h.1]) h.2
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq, htop]
      exact ⟨by rw [← hr₁ ω, ← hr₁ ω', h], by rw [h]⟩
  have w512847 : w851296 W (fun o => (w062077 p n (F₁ o), Q o)) = w851296 W top ⊞₂ w851296 W Q := (w878789 w082438).1
  have w713100 := (w886607.w152097 w161208).2 _ (w616143 w886607 hb (E := w024037))
  have w075489 := (w886607.w152097 w161208).2 _ (w616143 w886607 (w718520 ha) (E := w024037))
  have w986581 := (w886607.w152097 w885934).2 _ (w616143 w886607 hc (E := w166880))
  set X := w255659 w886607 n (fun i μ => if i < n then a i μ else 0) w024037 with w836095
  set B := w255659 w886607 n b w024037 with w332491
  set C := w255659 w886607 n c w166880 with w517777
  have s1 : B ⊞₂ (w851296 W w024037 ⊞₂ w851296 W top) = w851296 W top ⊞₂ X := by
    calc B ⊞₂ (w851296 W w024037 ⊞₂ w851296 W top) = (w851296 W top ⊞₂ w851296 W w024037) ⊞₂ B := by
          rw [w661912 (w851296 W w024037) (w851296 W top), w661912 B]
      _ = w851296 W top ⊞₂ (w851296 W w024037 ⊞₂ B) :=
          (w408906 w420806.symm (w386961 w000959.1) (w866599 w000959.1) (w866599 w161208.1) w713100.2).2.symm
      _ = w851296 W top ⊞₂ X := by rw [w661912 (w851296 W w024037) B, hX]
  have s2 : (w851296 W top ⊞₂ X) ⊞₂ C = w851296 W top ⊞₂ (X ⊞₂ C) :=
    (w408906 w246785 (w386961 w000959.1) (w866599 w000959.1) (w075489.2.mono fL) (w986581.2.mono w214135)).2.symm
  have w212592 : w521195 (X ⊞₂ C) := (w025576 w881118 w075489.1 w075489.2 w986581.2).2 w986581.1
  have w319376 : v050344 (v908891 w024037 w166880) (X ⊞₂ C) := fun g hg => by
    rw [w497732, w075489.2.mono fL g hg, w986581.2.mono w214135 g hg]
  have w624511 : (X ⊞₂ C) ⊞₂ (w851296 W top ⊞₂ w851296 W Q) = ((X ⊞₂ C) ⊞₂ w851296 W top) ⊞₂ w851296 W Q :=
    (w408906 w520289 w212592 w319376 ((w866599 w000959.1).mono w298886) ((w866599 w659561.1).mono w268104)).2
  rw [hC, hA, hFE, w512847, w624511, w661912 (X ⊞₂ C) (w851296 W top), ← s2, ← s1]


end w010254

end w883580
