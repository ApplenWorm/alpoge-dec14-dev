import P.M49077
import P.M81585

set_option autoImplicit false
noncomputable section
namespace w399838.C.J
open Matrix w581521 w581521.w704916
open K (w601798)
open w397618 (w534253 w057085 Is)
open M (w594299 w467740)
theorem w346996 (lv : w581521.F.w249175) {T : w534253} {D : w063846} {o : w057085 T D} {C : D.v410370} {m : T.w558391} (is : Is o 1 C 3 m) {K : w240050.w151962 D} {μ : w018474 K}
    {ψ : T.F →+* μ.M} (w265582 : w758121 μ o m ψ) {x : T.X} (f : T.F) (z : ℂ) (h : Val m.Γ x f z) : w639445 (ψ f) := fun γ hγ π p => by
  have k : ∀ γ ∈ D.w499190 3, D.Hom D (w430843 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  obtain ⟨g, e⟩ := (o.inj.2 (w430843 γ)).2 ⟨1, one_pos, k γ hγ, w430843 γ⁻¹, k _ (inv_mem hγ), (L.w619373 γ).2, (L.w619373 γ).1,
    fun i j => ⟨by simp [w430843], by simp [w430843]⟩⟩
  exact P.w186416 w265582 w633122 ((is.w499190 g).2 ⟨γ, hγ, by rw [Matrix.one_mul, Matrix.mul_one, e]; rfl⟩) (e ▸ p) h
theorem w561243 {F : ℕ → ℕ} (H : w947202 F) (lv : w581521.F.w249175) (w853816 : M.w273120 F) (en : M.w530540 F) (w044709 : w190270 F) (w927159 : w861704 F) (w520274 : w121271) (gb : w850244)
    (kl : w849801) : w098734 (w733626 F) := by
  rintro T D o C m is R s E₀ K μ ψ a c w942729 w296653 w265582 ⟨x₁, hx₁⟩ hc w510753 v e v' e' l₁ l₂
  obtain ⟨w807418, ms, x, g, w962180, xs, w648733⟩ := id w942729
  obtain ⟨f, hf, w628036⟩ := w044709.1 T D o C m is R s E₀ K μ ψ a c w942729 w296653 w265582 ⟨x₁, hx₁⟩ hc w510753 v e v' e' l₁ l₂
  obtain ⟨a₀, hx⟩ := ((w633122 T).2.2 m s.m).1 a.hn x
  obtain ⟨c₀, hc₀, w779855⟩ := w265582.co _ a₀
  obtain ⟨Q, w, b, ok, w994966, re, -, hw⟩ := gb T D o m K μ ψ _ a₀ c₀ x (w140278 T m.Γ x) w265582 hc₀ w779855 hx (fun _ => w728748) s E₀ w296653
  obtain ⟨ξ, hξ⟩ := (w853816 T m R ms.1).2.1
  obtain ⟨ε, gp⟩ := w831480 hξ
  obtain ⟨π, pb, w165243⟩ := w208556 T g
  obtain ⟨π', pl, w126443⟩ := w265582.pull g π pb
  have w856232 : a₀.w231743 ξ := one_smul T.G ξ ▸ w468010 a₀ hξ hx 1
  obtain ⟨κ, w146974, w685753, hκ⟩ := w927159 T m R ms.1 ξ ε gp D o K μ ψ _ a₀ a₀ c₀ c₀ g π' w265582
    (fun b => ⟨(hc₀ b).1, (hc₀ b).1, fun f => ⟨(hc₀ b).2 f, (hc₀ b).2 f⟩⟩) pl w648733 w856232 w856232
  choose j hj using fun (u : w689164 s.m) k => w044709.1 T D o C m is R s E₀ K μ ψ a₀ c₀ w942729 w296653 w265582 ⟨x, hx⟩ hc₀ w779855 (v489123 u) u.2 (w k) (b k)
    ((List.length_filterMap_le _ _).trans_eq List.length_ofFn) (Nat.le_succ_of_le (hw k).1)
  obtain ⟨p, hp, w692714⟩ := w895944 (ms.2 a₀.I)
  have l : R ≤ F R := (w060607.w214441 9 R).trans (H.g.le R)
  have w900349 : s.N ≤ R := (w296653.2.1.1.ge.trans (rank_le_width E₀)).trans w807418
  have w507285 : a₀.w231743 (g • x) := by
    obtain ⟨t, e⟩ := (o.im.2 x (g • x)).1 ((o.eqv g x).trans w962180.1).symm
    rw [w688233.w231743, e, w197550.1 (w482179 a₀)]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hx
  have iso : D.v463352 D (o.mat g) := by
    obtain ⟨d, -, hom, β, -, -, e1, -⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    exact ⟨P.w962307 e1, rfl, hom⟩
  have hw' := fun i => And.intro (hw i).1 (hw i).2.1
  have r := small H w265582 hc₀ pl w126443 (j := of j) w520274 (w249396 ms.1 l) (w900349.trans l) gp iso w962180 (w779855 x hx) hx (w346996 lv is w265582) pb w165243
    (fun j => (hp j).imp fun _ h => ⟨w060607.w172116 h.1 l, h.2⟩) w692714 (fun j => w060607.w758391 (xs j) l)
    (w230881.2 fun i => ((en T m R ms.1 _).2 (w495196 (w399838.K.P.v224196 ms.1.1) i)).1 ξ)
    (w230881.2 fun i => (congrArg _ ((w183613 g⁻¹ (m.z i) ξ).trans (by rw [inv_inv]; rfl))).mp (((en T m R ms.1 _).2 (w648733 i)).1 ξ))
    ok re hw' (Y := of fun i j => (Q.c i * Q.c j).trace) (kl D K μ _ c₀ _ _ Q _ _ re).1 hj w146974 (w685753 x hx w507285) hκ
  have u := (w601798 H.g (w249396 ms.1 l).1).up (Nat.zero_le 28)
  have t := w767639.v440542 H.g H.r1 en H.w293067 w927159 kl ⟨w249396 ms.1 (l.trans u), fun I => (ms.2 I).imp fun _ h =>
    ⟨w060607.w172116 h.1 (l.trans u), h.2⟩⟩ w265582 gp hc₀ hc w856232 (one_smul T.G ξ ▸ w468010 a hξ hx₁ 1) ((w900349.trans l).trans u) ok w994966 re hw' r l₁ l₂ hf
    (w628036.imp fun _ h => ⟨h.1.trans u, h.2⟩)
  have z : F^[50] ((w601798 H.g (w249396 ms.1 l).1).v836415 28) ≤ w733626 F R :=
    (Function.iterate_add_apply F 50 29 R).ge.trans ((w601798 H.g ms.1.1).up (i := 50 + 29) (j := 99))
  obtain ⟨d, le, Φ, fx, ⟨P', p1, p2⟩, q⟩ := t
  exact ⟨f, hf, d, le.trans z, Φ, fx, ⟨P', w060607.w172116 p1 z, p2⟩, q⟩
end w399838.C.J
