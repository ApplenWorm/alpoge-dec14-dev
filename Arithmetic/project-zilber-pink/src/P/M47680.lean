module
public import P.M43883
public import P.M32126
public import P.M08004

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w903466 v767560 w191077

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)

theorem w745757 {e e' : w131897 → ZMod p} (he : w369767 (v908891 e e')) {Δ : Type} {Z : w131897 → Δ}
    (w512847 : Indep (v908891 e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, w485894 p (d v)) (hc : ∀ v, w485894 p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => (D.w173384 (d v) (w339665 e e' v) ⊞₂ (D.w173384 (c v) e ⊞₂ D.w173384 (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * w322081 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        w225675 (v812354 p N y s) ^ 2 := by
  classical
  set E : Fin 2 → w131897 → ZMod p := ![e, e']
  have w004449 : w369767 fun ω α => E α ω := by
    have h := w063112.w523873 he (finTwoArrowEquiv (ZMod p)).symm
    convert h using 2 with ω
    funext α
    fin_cases α <;> simp [E, v908891]
  obtain ⟨B, w561386, w777230⟩ := w369767.w503276 he w512847
  have hB : B.Is fun ω α => E α ω := by
    unfold w036615.Is at w561386 ⊢
    rw [← w561386]
    ext a b
    change (fun α => E α a) = (fun α => E α b) ↔ v908891 e e' a = v908891 e e' b
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      have h1 : e a = e b := congrArg Prod.fst h
      have h2 : e' a = e' b := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [E, h1, h2]
  obtain ⟨B', hm, hF, -, hH⟩ := D.w361818 w004449 hB
  have w105405 : ∀ v : OnePoint (ZMod p), w509259 p 2 (w924615 v) := by
    intro v l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [Finset.mem_range]
    by_contra h2
    apply hl
    have h0 : l ≠ 0 := by omega
    have h1 : l ≠ 1 := by omega
    induction v using OnePoint.rec with
    | infty => simp [w924615, w357961.w080701.e, Finsupp.single_apply, Ne.symm h1]
    | coe s => simp [w924615, w357961.w080701.e, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
  have w745081 : ∀ γ, w485894 p γ → ∀ v, B'.F γ (w924615 v) = D.w173384 γ (w339665 e e' v) := by
    intro γ hγ v
    rw [hF γ (w924615 v) hγ (w888454 v) (w105405 v)]
    congr 1
    funext ω
    induction v using OnePoint.rec with
    | infty => simp [w924615, w339665, Fin.sum_univ_two, E, w357961.w080701.e]
    | coe s => simp [w924615, w339665, Fin.sum_univ_two, E, w357961.w080701.e, ZMod.natCast_zmod_val]
  have hV : ∀ γ, w485894 p γ → w714229.V B' γ = D.w173384 γ e ⊞₂ D.w173384 γ e' := by
    intro γ hγ
    unfold w714229.V
    have i0 : w509259 p 2 (w357961.w080701.e p 0) := by
      intro l hl
      simp [w357961.w080701.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    have w674330 : w509259 p 2 (w357961.w080701.e p 1) := by
      intro l hl
      simp [w357961.w080701.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    rw [hF γ _ hγ (v107074 0) i0, hF γ _ hγ (v107074 1) w674330]
    congr 2 <;> funext ω <;> simp [Fin.sum_univ_two, E, w357961.w080701.e]
  have hunif : ∀ s : OnePoint (ZMod p), w369767 (w339665 (p := p) e e' s) := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact w063112.w949131 he
    | coe s =>
      let f : ZMod p × ZMod p →+ ZMod p :=
        AddMonoidHom.fst _ _ + (AddMonoidHom.mulLeft ((s.val : ZMod p))).comp (AddMonoidHom.snd _ _)
      have hf : Function.Surjective f := fun a => ⟨(a, 0), by simp [f]⟩
      have h := w369767.comp he (w904530 f hf)
      convert h using 1
      funext ω
      simp [f, w339665, v908891]
  have hon : ∀ s : OnePoint (ZMod p), ∀ γ, w485894 p γ →
      w521195 (D.w173384 γ (w339665 e e' s)) ∧ B.w662836 (D.w173384 γ (w339665 e e' s)) := by
    intro s γ hγ
    have hu : w369767 fun ω (_ : Unit) => w339665 (p := p) e e' s ω := by
      have h := w063112.w523873 (hunif s) (Equiv.funUnique Unit (ZMod p)).symm
      convert h using 2 with ω
      funext u
      simp
    obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) => w339665 (p := p) e e' s) hu
    have hx := hK _ (hmem γ () hγ)
    refine ⟨hx.1, v050344.on hx.2 ?_⟩
    unfold w036615.w901580
    rw [← w561386]
    intro a b hab
    change v908891 e e' a = v908891 e e' b at hab
    have h1 : e a = e b := congrArg Prod.fst hab
    have h2 : e' a = e' b := congrArg Prod.snd hab
    change (fun _ : Unit => w339665 (p := p) e e' s a) = fun _ : Unit => w339665 (p := p) e e' s b
    induction s using OnePoint.rec with
    | infty => simp [w339665, h2]
    | coe s => simp [w339665, h1, h2]
  have w365541 : ∀ s : OnePoint (ZMod p), (∀ l, 2 ≤ l → w953457 s (Finsupp.single l 1) = 0) ∧ w953457 s ≠ 0 := by
    intro s
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      induction s using OnePoint.rec with
      | infty => simp [w953457, w864331, Finsupp.single_apply, Ne.symm h0]
      | coe s => simp [w953457, w864331, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
    · have h1 := (w559240 (s := s) (t := OnePoint.infty)).1 (by rw [h]; rfl)
      have h2 := (w559240 (s := s) (t := ((0 : ZMod p) : OnePoint (ZMod p)))).1 (by rw [h]; rfl)
      rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hpos : ∀ v ∈ N, ∀ γ, w485894 p γ → w714229.v010796 B' γ (y v) := by
    intro v w573381 γ hγ s
    have hoff : B.w932892 W (y v) := v050344.v187697 (hy v w573381) w777230
    constructor
    · have h := hon s γ hγ
      change 0 ≤ w530770 (y v) (B'.F γ (w924615 s))
      rw [w745081 γ hγ s, w044525, w887121 h.1 h.2 hoff]
    · have h := hH γ (w953457 s) hγ (w365541 s).1 (w365541 s).2
      change 0 ≤ w530770 (y v) (B'.H γ (w953457 s))
      rw [w044525, w887121 h.1 h.2 hoff]
  have w459568 : v812354 p N (fun v => (D.w173384 (d v) (w339665 e e' v) ⊞₂ (D.w173384 (c v) e ⊞₂ D.w173384 (c v) e')) ⊞₂ y v) s =
      v812354 p N (fun v => (w714229.v957874 B' (d v) v ⊞₂ w714229.V B' (c v)) ⊞₂ y v) s := by
    congr 1
    funext v
    rw [hV (c v) (hc v)]
    change _ = (B'.F (d v) (w924615 v) ⊞₂ _) ⊞₂ y v
    rw [w745081 (d v) (hd v) v]
  rw [w459568, w184830 B' N d c hd hc hpos s, hm]

end w883580.Cone
