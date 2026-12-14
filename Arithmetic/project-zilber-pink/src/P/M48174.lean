module
public import P.M74850
public import P.M39319
public import P.M81204
public import P.M36440
public import P.M49111
public import P.M45846
public import P.M91076

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w140910
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w883580

variable {p : ℕ} [Fact p.Prime]

theorem w067132 {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem w667898 {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def w960688 (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem w440379 {q : ℕ} [NeZero q] {F₁ F₂ : w131897 → ZMod q} (h : w369767 (v908891 F₁ F₂)) (c : ZMod q) :
    w369767 (v908891 (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (w546029 (w960688 q c))


theorem w790017 {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [w667898, w667898 x, w667898 y, map_add, map_mul, map_natCast]

theorem w484689 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] (e : Γ ≃ Δ × Θ) :
    v527728 fun a => (e a).1 := by
  intro c
  have h₁ : Nat.card {a // (e a).1 = c} = Nat.card {x : Δ × Θ // x.1 = c} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have e₂ : {x : Δ × Θ // x.1 = c} ≃ Θ :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(c, t), rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, h⟩ := x
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [h₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, mul_comm]

theorem w222864 {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : w131897 → ZMod (p ^ (n + 1))} {R R' : w131897 → ρ} {w651553 w479881 : w131897 → ZMod (p ^ n)}
    (hu : w369767 fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = w651553 o + v * w479881 o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = w479881 o) :
    w369767 fun o => ((w651553 o, w479881 o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, w630299, hr⟩, w802162, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := w067132 hA' w630299
    have hb : b = b' := w067132 hB w802162
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc := hu.comp (w484689 e)
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem w961177 {Γ : Type} {L : w131897 → Γ} {I : Finset v642603} (h : w704569 L (w886509 I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem w854718 {W : w630197 p} [W.IsDense] {I₀ : Finset v642603} {η δ : ℝ} {u u' : W.M.F}
    (hu : w445844 I₀ η u) (h : dist u' u ≤ δ) : w445844 I₀ (η + δ) u' := by
  have hc := w140289 (X := W.M.F) (w886509 I₀)
  have hC := hc.1.w014900 hc.2
  unfold w445844 at *
  calc dist u' (w831599 (w886509 I₀) u') ≤ dist u' (w831599 (w886509 I₀) u) := w655158 hC _ (w441289 hC u)
    _ ≤ dist u' u + dist u (w831599 (w886509 I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem w040383 {W : w630197 p} [W.IsDense] {I₀ : Finset v642603} {Γ Δ : Type} {L : w131897 → Γ}
    {Z : w131897 → Δ} {δ : ℝ} (hL : w704569 L (w886509 I₀)) (h : dist (w851296 W L) (w851296 W Z) ≤ δ) : w445844 I₀ δ (w851296 W Z) := by
  have h0 : w445844 I₀ 0 (w851296 W L) := w362553 (v050344.mono (w866599 (w961177 hL)) hL)
  simpa using w854718 h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)

theorem w082297 {n : ℕ} : w849085 n (Cone.w398937 n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.w398937; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.w398937; split_ifs <;> simp
  · unfold Cone.w398937; split_ifs <;> first | omega | simp
  · unfold Cone.w398937; simp [show ¬ m < n by omega]

open w154282 in
theorem w766824 {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : w849085 n ω) :
    w551851 ω n = ω + Cone.w398937 n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [w551851, Cone.w398937, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

open w154282 in
theorem w121980 (hW : w356041) {n : ℕ} {ρ' : Type} {A : w131897 → ZMod (p ^ (n + 1))} {w608293 : w131897 → ρ'}
    {w024037 F₂ : w131897 → ZMod (p ^ n)} {ω : ℕ → ℝ → ℝ≥0} (hω : w849085 n ω)
    (w418967 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = w024037 o) (hU : w369767 (v908891 w024037 F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), w608293 o)) (v908891 w024037 F₂)) :
    (w255659 S n ω w024037 ⊞₂ w255659 S n ω F₂) ⊞₂ w851296 W (v908891 A w608293) =
      (w255659 S n (w551851 ω n) w024037 ⊞₂ w255659 S n ω F₂) ⊞₂ w851296 W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), w608293 o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : w131897 → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), w608293 o) with w512847
  have hL : w369767 w024037 := hU.v206528
  have w707145 : w255659 S n (Cone.w398937 n 1) w024037 = w851296 W w024037 := by
    rw [Cone.w206136 S hW le_rfl hL]
    congr 1
    funext o
    simp [Function.comp, v040221]
  have w189426 : Indep w024037 Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : w851296 W (v908891 A w608293) = w851296 W w024037 ⊞₂ w851296 W Z := by
    have h1 : w851296 W (v908891 A w608293) = w851296 W (v908891 w024037 Z) := by
      apply w715882
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have w755786 : A o = A o' := w067132 ((w418967 o).trans (h1.trans (w418967 o').symm)) h3
        show (A o, w608293 o) = (A o', w608293 o')
        rw [w755786, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (w024037 o, (((((A o)).val / p ^ n : ℕ) : ZMod p), w608293 o)) = (w024037 o', (((((A o')).val / p ^ n : ℕ) : ZMod p), w608293 o'))
        rw [← w418967 o, ← w418967 o', h1, h2]
    rw [h1, (w878789 w189426).1]
  have hB : w255659 S n (w551851 ω n) w024037 = w255659 S n ω w024037 ⊞₂ w851296 W w024037 := by
    rw [w766824 hω, Cone.w890105 S hω w082297 hL, w707145]
  obtain ⟨ℒ, w900957, hmem, hfix, -⟩ := S.w500293 (w369767.w224264 hU)
  have hu : w255659 S n ω w024037 ∈ ℒ := hmem 0 _ (Cone.w616143 S hω)
  have hw : w255659 S n ω F₂ ∈ ℒ := hmem 1 _ (Cone.w616143 S hω)
  have hf : w851296 W w024037 ∈ ℒ := w707145 ▸ hmem 0 _ (Cone.w616143 S w082297)
  have w619250 : w704569 (fun o (α : Fin 2) => ![w024037, F₂] α o) (v908891 w024037 F₂) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have w410755 : ∀ x ∈ ℒ, v050344 (v908891 w024037 F₂) x := fun x hx => (hfix x hx).2.mono w619250
  have key := (w408906 (W := W) hI (w386961 hI.1) (w866599 hI.1) (w410755 _ hf)
    (w410755 _ (w900957.box _ hu _ hw))).2
  rw [hA, hB]
  calc (w255659 S n ω w024037 ⊞₂ w255659 S n ω F₂) ⊞₂ (w851296 W w024037 ⊞₂ w851296 W Z)
      = (w851296 W Z ⊞₂ w851296 W w024037) ⊞₂ (w255659 S n ω w024037 ⊞₂ w255659 S n ω F₂) := by
        rw [w661912 (w851296 W w024037) (w851296 W Z), w661912]
    _ = w851296 W Z ⊞₂ (w851296 W w024037 ⊞₂ (w255659 S n ω w024037 ⊞₂ w255659 S n ω F₂)) := key.symm
    _ = (w851296 W w024037 ⊞₂ (w255659 S n ω w024037 ⊞₂ w255659 S n ω F₂)) ⊞₂ w851296 W Z := w661912 _ _
    _ = ((w255659 S n ω w024037 ⊞₂ w851296 W w024037) ⊞₂ w255659 S n ω F₂) ⊞₂ w851296 W Z := by
        rw [← w900957.v084743 hf hu hw, w661912 (w851296 W w024037) (w255659 S n ω w024037)]



theorem w662730 (hW : w356041) {n : ℕ} {ρ' : Type} {A B : w131897 → ZMod (p ^ (n + 1))} {w608293 : w131897 → ρ'}
    {w024037 F₂ : w131897 → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : w849085 n a₀) (hc : w849085 n c)
    (w963259 : ∀ i, ∀ μ ∈ v383305 p, a i μ = (a₀ + Cone.w398937 (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (w268075 : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = w024037 o) (w253754 : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : w369767 (v908891 A B)) (hI : Indep w608293 (v908891 A B)) :
    (w255659 S (n + 1) a A ⊞₂ w255659 S (n + 1) c B) ⊞₂ w851296 W w608293 =
      (w255659 S n a₀ w024037 ⊞₂ w255659 S n c F₂) ⊞₂ w851296 W (v908891 A w608293) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : w369767 A := hU.v206528
  have hB : w369767 B := (hU.comp (w546029 (Equiv.prodComm _ _))).v206528
  have ha₀' : w849085 (n + 1) a₀ :=
    ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun m hm => ha₀.2.2.2 m (by omega)⟩
  have hc' : w849085 (n + 1) c :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  have w707145 : w255659 S (n + 1) (Cone.w398937 (n + 1) 1) A = w851296 W A := by
    rw [Cone.w206136 S hW le_rfl hA]
    congr 1
    funext o
    simp [Function.comp, v040221]
  have hPa : w255659 S (n + 1) a A = w255659 S (n + 1) a₀ A ⊞₂ w851296 W A := by
    rw [Cone.w530472 S w963259, Cone.w890105 S ha₀' w082297 hA, w707145]
  have w960052 : w255659 S (n + 1) a₀ A = w255659 S n a₀ w024037 := by
    rw [(Cone.w761562 S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, v040221, w268075]
  have w171211 : w255659 S (n + 1) c B = w255659 S n c F₂ := by
    rw [(Cone.w761562 S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, v040221, w253754]
  have w180920 : Indep A w608293 := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : w851296 W (v908891 A w608293) = w851296 W A ⊞₂ w851296 W w608293 := (w878789 w180920).1
  obtain ⟨ℒ, w900957, hmem, hfix, -⟩ := S.w500293 (w369767.w224264 hU)
  have hu : w255659 S (n + 1) a₀ A ∈ ℒ := hmem 0 _ (Cone.w616143 S ha₀')
  have hw : w255659 S (n + 1) c B ∈ ℒ := hmem 1 _ (Cone.w616143 S hc')
  have hf : w851296 W A ∈ ℒ := w707145 ▸ hmem 0 _ (Cone.w616143 S w082297)
  have w619250 : w704569 (fun o (α : Fin 2) => ![A, B] α o) (v908891 A B) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have w410755 : ∀ x ∈ ℒ, v050344 (v908891 A B) x := fun x hx => (hfix x hx).2.mono w619250
  have key := (w408906 (W := W) hI (w386961 hI.1) (w866599 hI.1) (w410755 _ hf)
    (w410755 _ (w900957.box _ hu _ hw))).2
  rw [hPa, ← w960052, ← w171211, hF]
  set u := w255659 S (n + 1) a₀ A
  set w := w255659 S (n + 1) c B
  calc ((u ⊞₂ w851296 W A) ⊞₂ w) ⊞₂ w851296 W w608293 = (w851296 W A ⊞₂ (u ⊞₂ w)) ⊞₂ w851296 W w608293 := by
        rw [w661912 u (w851296 W A), w900957.v084743 hf hu hw]
    _ = w851296 W w608293 ⊞₂ (w851296 W A ⊞₂ (u ⊞₂ w)) := w661912 _ _
    _ = (w851296 W w608293 ⊞₂ w851296 W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (w851296 W A ⊞₂ w851296 W w608293) := by rw [w661912 (w851296 W w608293) (w851296 W A), w661912]


end Cone

end w883580.w140910
