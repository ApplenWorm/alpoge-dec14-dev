import P.M03893
import P.M86607
import P.M93128
import P.M09601
import P.M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w101995
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open w933418 (w940399 v159054 v083616 w846758 w253276 w263970)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N d k : ℕ} {α β : w427199 D.n ℚ} {y y' : w295602 D.n ℝ} {E E' : w387038 e}
  {κ κ' : w427199 D.n (w119390 p)}
section
variable {a a' : w873598 e L} {ξ w005195 Γ}
variable (w644784 : w460388) {φ : a.R →+* a.R} (l : w933418.Lift a φ) {x : a.R →+* e.W}
include w644784 l
end
variable {a a' : w873598 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : w940399 D D p e.δ ∧ w846758 e.w D e.δ) (m : a ∈ e.𝒜 3) (l : w933418.Lift a φ)
  (f : w933418.w925180 (e.Φ a φ))
include h3 hδ m l f
variable (w597550 : w581521.E.w102596 D) (m' : a' ∈ e.𝒜 3)
include w597550 m'
omit h3 hδ m l f w597550 m' in
theorem w103598 (w644784 : w460388) (ty : w372996) (nat : w123242) (w656176 : w186554) (w763651 : w937554) (w022064 : w526299) (w227681 : w153586) (w066701 : w220994) : w804083 := fun D 𝒞 g s => by
  obtain ⟨c1, _, w022064⟩ := w022064 D 𝒞 g s
  obtain ⟨c2, -, w227681⟩ := w227681 D 𝒞 g s
  obtain ⟨w915672, -, w066701⟩ := w066701 D 𝒞 g s
  obtain ⟨w905775, -, K⟩ := w575629 (w901604 (w990750.w422338 ty nat w656176)) D 𝒞 g s
  refine ⟨c1 + c2 + w915672 + w905775, by omega, fun p _ e u l N α w113447 => ?_⟩
  have c := Nat.coprime_one_left p
  have one : v747052 D p 1 := ⟨1, c, w150567⟩
  replace K : w990750.w613442 p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, w368920, -⟩, w022064⟩ := w022064 p e u (by omega)
  replace w227681 := w227681 p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, w443317, -⟩ := id w113447
  replace w066701 := w066701 p e u (by omega) N α D.y₀ 1 1 α w113447 one one (by simp) hα 1 c
  have w597550 := (w763651 D _ s e.w641148).1
  obtain ⟨-, P, -, w492604, -⟩ := w644784.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.w369873.cover 1 (v159054 1 D.y₀) c (by rw [w221738]; exact w238020 o₁)
  obtain ⟨φ₀, l₀⟩ := w990750.w305302 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.w369873.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.w369873.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c w150567 u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.w369873.cover 1 (v159054 α (v159054 1 D.y₀)) c (by rw [w221738]; exact w238020 w443317)
  obtain ⟨φ₁, l₁⟩ := w990750.w305302 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := w066701 a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, w005195, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.w369873.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← w344415, RingHom.comp_apply, ← w303627]
    exact ((w227681 a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, w846178, rfl, rfl, t⟩ := w066701 a m a' m' ξ w005195 E E' o o'
  obtain ⟨w603763, w777816, cm, -, off, -⟩ := w227681 a m a' m' N _ U x x' Γ fa
  have w481483 : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp w846178
  obtain ⟨_, _, v, t'⟩ := off _ w481483
  obtain ⟨w, ε, k, w873955, w636152, -, w564829⟩ := w022064 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => w671525 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := w046201 w644784 l K m f fun G b => w466390 w873955.1 w636152 (w885129 _) (w564829 G b)
  obtain ⟨h', b'⟩ := w046201 w644784 l' K m' f' (x := z.comp x') fun G b' => w304167 (w384863 w777816 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (w841299 q t1 t).ne_zero (((v722287 e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P w492604 b b') ▸ w318516 (w384863 (w384863 w777816 z) _) (w384863 (v687841.1 f) _))
  exact ⟨v321794 w597550 t t' v, v113116 K.hp.2 w368920.del m l f w597550 m' (w480588 v387606 ev) t fun r k => by
    have := w820787 (e.ι.comp z) U.j x x' Γ r
    rw [w481483] at this
    rw [← this, v750018 U.pad fun i => w603763 i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    w731638 K.hp.2 w368920.del m l f w597550 m' w644784 l' f' t h h' (cm _ _ z _ _ P w492604 b b')⟩
end w581521.w556393.w101995
