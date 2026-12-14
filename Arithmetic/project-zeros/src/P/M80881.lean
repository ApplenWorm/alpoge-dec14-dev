module

public import P.M01645
import P.M78143
import P.M59184
import P.M01722
import P.M68071
import P.M90102
import P.M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

theorem w714004 (S : w911996 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w883580.w849085 n (A α)) (ϱ : ℝ≥0) {G : w131897 → σ → ZMod (p ^ n)}
    {T : w131897 → Θ} (hG : w369767 G) (w232560 : Indep G T) {y : W.M.F} (hy : v050344 T y) :
    (y ⊞₂ w883580.Cone.v896483 S n A G) ⊞₂ ϱ • w851296 W T = y ⊞₂ (w883580.Cone.v896483 S n A G ⊞₂ ϱ • w851296 W T) := by
  set c : w131897 → Unit := fun _ => () with hc
  have w464652 : Loc T := w232560.2.1
  have w825366 : Loc (v908891 G T) := Loc.v908891 w232560.1 w464652
  have w146453 : Indep c (v908891 G T) := (v724198.w873154 w825366).symm
  have w251034 : Indep c T := (v724198.w873154 w464652).symm
  have w965606 : Indep G (v908891 c T) := (Indep.v084743 w146453 w232560).2
  have hm := (w883580.Cone.w339247 S hA).w252960 G hG
  have hmf : v050344 G (w883580.Cone.v896483 S n A G) := w883580.Cone.w320221 S hA hG
  have h0 : w521195 (0 : W.M.F) := w703576.w019281
  have w501297 : v050344 c (0 : W.M.F) := fun g _ => w834850 g
  have hF : v050344 T (ϱ • w851296 W T) := w181844.w979112 (w866599 w464652) ϱ
  have e1 := w565168.w267797 w965606 w251034 hm hmf h0 w501297 hy hF
  have e2 := w565168.w267797 w146453 w232560 h0 w501297 hm hmf hy hF
  simp only [w360789, w305512] at e1 e2
  rw [w661912 y, ← e1, e2]

theorem w604777 (S : w911996 D) {n : ℕ} {σ Θ : Type} [Fintype σ] [DecidableEq σ] [Fintype Θ]
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w883580.w849085 n (A α)) {ϱ : ℝ≥0} (w041845 : ∀ α, ∀ μ ∈ v383305 p, A α 0 μ ≤ ϱ)
    {F : w131897 → σ → ZMod (p ^ n)} {T : w131897 → Θ} (hU : w369767 (v908891 F T)) {y : W.M.F} (hy : v050344 T y)
    (u : σ → (ZMod (p ^ n))ˣ) (φ : σ → Θ → ZMod (p ^ n)) :
    (y ⊞₂ w883580.Cone.v896483 S n A fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • w851296 W T =
      (y ⊞₂ w883580.Cone.v896483 S n A F) ⊞₂ ϱ • w851296 W T := by
  classical
  obtain ⟨w594631, -, w601808⟩ := w250976.1 hU
  set e : Θ → (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) := fun t =>
    (Equiv.piCongrRight fun α => Units.mulLeft (u α)).trans (Equiv.addRight fun α => φ α t) with he
  obtain ⟨w590558, w772778⟩ := w601808.w381272 w594631 e
  have hF' : (fun ω => e (T ω) (F ω)) = fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω) := by
    funext ω α
    rfl
  rw [hF'] at w590558 w772778
  have hshift : w883580.Cone.v896483 S n A (fun ω α => (u α : ZMod (p ^ n)) * F ω α + φ α (T ω)) ⊞₂ ϱ • w851296 W T =
      w883580.Cone.v896483 S n A F ⊞₂ ϱ • w851296 W T := by
    obtain ⟨w745764, hi'⟩ := w601808.w381272 w594631 fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
    have key := w548543 (w883580.Cone.w339247 S hA).eqv (w883580.Cone.w717079 S hA w041845) w745764 hi'
      fun d α => φ α d
    have w721131 : ∀ α, w369767 fun ω => F ω α := fun α =>
      w594631.comp (w904530 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
    have w266278 : w883580.Cone.v896483 S n A (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (F ω)) =
        w883580.Cone.v896483 S n A F :=
      w660159 fun α _ => w883580.Cone.w865065 S (hA α) (u α) (w721131 α)
    rw [w266278] at key
    exact key
  rw [w714004 S hA ϱ w590558 w772778 hy, w714004 S hA ϱ w594631 w601808 hy, hshift]

end w920300.v493898
