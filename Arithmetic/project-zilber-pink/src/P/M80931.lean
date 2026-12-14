import P.M31397
import P.M86607
import P.M94339
import P.M09601
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A MvPowerSeries
open w559729 (w179757 w860305 w433939 w939312 w835229 w384863 w769529 w449680)
open w990750 (w613442 w378780 w803677 w084451 w612098 w219399 w305302)
open w933418 (w940399 v159054 v083616 w289150)
variable {D : w063846} {𝒞 : D.v410370} {p M N L L' : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {y y' z z' : w295602 D.n ℝ} {α β : w427199 D.n ℚ}
  {u u' v v' κ : w427199 D.n (w119390 p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : w289150 e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
section
variable (K : w613442 p e.H e.μ ⊤) (T : w534253 u τ' ι)
include T
include K
end
variable (h3 : 3 < p) (G : w161820 e e.v.σ τ')
include G
include h3
variable (fn : w365847) (w482155 : w700457) (c : M.Coprime p) {a a' b b' : w289150 e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : w534253 u τ' ι) (T' : w534253 u' τ' ι') (w655860 : κ ∈ w784683 D p 3)
include fn w482155
include c T T' w655860
omit h3 G fn w482155 c T T' w655860
theorem w536320 (fn : w365847) (w482155 : w700457) (w644784 : w460388) (w603763 : w300258) (ty : w372996) (nat : w123242) (w656176 : w186554) (grp : w843167) (w165869 : w507043) :
    w755370 := fun D 𝒞 g w996693 => by
  obtain ⟨c1, -, K⟩ := w990750.w422338 ty nat w656176 _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g w996693
  obtain ⟨w915672, -, w165869⟩ := w165869 D 𝒞 g w996693
  refine ⟨c1 + c2 + w915672 + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, w456038, w475049, w303567⟩, ⟨k', w824431, w353047, w629055⟩, st⟩ w593578 w430135 => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace w165869 := fun P => (w165869 p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ v387606 (by omega) (w990750.w569586 e.tow681938)
  have h3 := K.hp.2
  simp only [pow_one] at w165869
  obtain ⟨τ', G⟩ := (w995517 h3 fn grp).1
  have bij := (w644784.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, w296213 w603763 bij 𝔞.ok⟩, rfl, rfl, ⟨_, w620125 (.inr rfl) w456038, w384863 w475049 e.σ.toRingHom,
    ?_⟩, ⟨_, w620125 (.inr rfl) w824431, w384863 w353047 e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (w165869 P P' w593578).2.2.2.2 _ _ w303567
    rwa [Matrix.map_mul] at this
  · have := (w165869 Q Q' w430135).2.2.2.2 _ _ w629055
    rwa [Matrix.map_mul, w246279] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, w845128, ma', w117922, w634411, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => w073508 (w238020 o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => w073508 (w238020 o.1))
  obtain ⟨b, ι, T⟩ := w389970 h3 G (c.pow_left 2) w845128 m
  obtain ⟨b', ι', T'⟩ := w389970 h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, w630743, t1⟩ := w137984 G w603763 K T m w117922 t
  obtain ⟨Q₂, a2, w367541, t2⟩ := w137984 G w603763 K T' m' w634411 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := v015092 w603763 v387606 r.w857491.1
  rw [w246279, ← v817012 _ (w664998 q N)] at t2
  have ψ' := w128240 h3 G fn w482155 (c.pow_left 2) T T' (w459576 w634411 (w520097 h3 w117922)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.v685860 K r.w318654.1 fun φ => w378780 s (ty φ) (w084451 s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, v817012 _ s1, Matrix.map_mul (f := MvPowerSeries.map e.w836620), Matrix.map_mul (f := MvPowerSeries.map e.w836620),
    w769529 (w433939 z), w883372 q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((w165869 P P' w593578).1 _ _ w630743).1 e1, ((w165869 Q Q' w430135).1 _ _ w367541).1 e2, T.m.2, T'.m.2, a1 ▸ w459576 m.1 w117922,
    a2 ▸ w459576 m'.1 w634411, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'
end w581521.w380013.Y
