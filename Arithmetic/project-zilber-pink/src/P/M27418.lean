import P.M41225
import P.M72960
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w497653
open Matrix Complex Filter Topology w581521.L w172291
open w964983 (w379299)
variable {D : w063846} {K : w151962 D} {k w : ℕ} {f f' φ : w585939 D} {c d : w773707 D} {g : w427199 D.n ℝ} {u m : w427199 D.n ℂ} {x y z : w295602 D.n ℝ}
  (cn : w964983.w731612) (w109143 : N.w781405) (w040329 : w650551) (w648164 : w410158)

theorem w932147 (h : y ∈ D.X) : N.w165337 D 1 y y := ⟨h, by rw [one_mulVec, sub_self, mulVec_zero]⟩
theorem w141565 {e} (he : w705121 D e) (h : u * e.map ofReal = m * e.map ofReal) (hx : x ∈ D.X) (t : N.w165337 D u x y) : N.w165337 D m x y := by
  have : ∀ u : w427199 D.n ℂ, u *ᵥ v337716 x = (u * e.map ofReal) *ᵥ v337716 x := fun u => by rw [← mulVec_mulVec, ← w801708, he.1 x hx]
  rwa [N.w165337, this, ← h, ← this]
theorem w990965 (a : w379299 D g) : N.v298013 D (g.map ofReal) := w599469 ofRealHom a.1
section
include w109143
theorem w354353 (hx : x ∈ D.X) (a : N.v298013 D u) (b : N.v298013 D m) (t : N.w165337 D u x y) : N.w165337 D m y z ↔ N.w165337 D (m * u) x z :=
  (((w109143 D).2.2 x hx).2.2.2 u y a t).2.1 m z b
theorem w693290 (hx : x ∈ D.X) (a : N.v298013 D u) (t : N.w165337 D u x y) : N.w165337 D u⁻¹ y x :=
  (w354353 w109143 hx a (w570534 a) t).2 (by rw [nonsing_inv_mul _ a.1]; exact w932147 hx)
include cn w040329 K
theorem w530943 (hx : x ∈ D.X) (a : N.v298013 D u) (b : N.v298013 D m) (t : N.w165337 D u x y) (t' : N.w165337 D m y z) :
    w367446 D u w (w367446 D m w f) x = w367446 D (m * u) w f x := by
  rw [w367446, w367446, w367446, (w040329 D K u a x hx y t).1, (w040329 D K m b y t.1 z t').1,
    (w040329 D K _ (w487337 b a) x hx z ((w354353 w109143 hx a b t).1 t')).1, ((cn D).1 u a x hx y t).2.1 m, mul_pow, div_div]
end
section
include cn w040329 K
theorem w387397 (a : w379299 D g) (hx : x ∈ D.X) : w367446 D (g.map ofReal) w f x = v276258 D g w f x := by
  rw [w367446, (w040329 D K _ (w990965 a) x hx _ (((cn D).2.1 g a).2 x hx)).1, v276258]
theorem w583440 (a : w379299 D g) {T W} (t : IsCompact T) (w370229 : T ⊆ D.X) (o : v522024 D W) (h : ∀ x ∈ T, g *ᵥ x ∈ W) :
    ∀ᶠ m in 𝓝 (g.map ofReal), N.v298013 D m → ∀ x ∈ T, N.w165337 D m x (v481252 D m x) ∧ v481252 D m x ∈ W :=
  (t.eventually_forall_of_forall_eventually (P := fun m x => x ∈ D.X → N.v298013 D m → N.w165337 D m x (v481252 D m x) ∧ v481252 D m x ∈ W)
    fun y hy => by
      have := (w040329 D K _ (w990965 a) y (w370229 hy) _ (((cn D).2.1 g a).2 y (w370229 hy))).2.1 W (o _ (h y hy)).2
      rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at this
      exact this.mono fun _ k b => k ⟨trivial, b⟩).mono fun _ k b x hx => k x hx (w370229 hx) b
end
include w040329 K in
theorem w954094 (a : N.v298013 D u) (hx : x ∈ D.X) (t : N.w165337 D u x y) {P : w295602 D.n ℝ → Prop} (h : ∀ᶠ z in 𝓝[D.X] y, P z) :
    ∀ᶠ z in 𝓝[D.X] x, N.w165337 D u z (v481252 D u z) ∧ P (v481252 D u z) :=
  ((w040329 D K u a x hx y t).2.1 _ h).curry.self_of_nhds.mono fun _ k => k a
include w648164
theorem w145165 (h : K.J d k f f') : K.J d k f φ ↔ f' =ᶠ[𝓝[D.X] d.y'] φ := ((w648164 D K d).2.2.2.1 k f f' h).2.2.2.1 φ
theorem w499379 (h : K.J d k f f') : w608761 D f' d.y' := ((w648164 D K d).2.2.2.1 k f f' h).2.1
theorem v122109 (d : w773707 D) (a : N.v298013 D u) (hx : x ∈ D.X) (t : N.w165337 D u x y) : ∃ e : w773707 D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = y ∧ e.h = u ∧
    K.lam e = 1 ∧ ∀ w f, w608761 D f y → ∀ φ, φ =ᶠ[𝓝[D.X] x] w367446 D u w f → K.J e w φ f := by
  obtain ⟨e, e1, rfl, rfl, rfl, w574061⟩ := (w648164 D K d).2.2.2.2.2.2.2.2.2 u a x hx y t
  exact ⟨e, e1, rfl, rfl, rfl, w574061, fun w f h φ k => (((w648164 D K e).2.2.2.2.2.2.2.2.1 e1).2 w φ f).2 ⟨h, by rwa [w574061, one_pow, one_smul]⟩⟩
theorem post (d : w773707 D) (a : N.v298013 D u) (hx : x ∈ D.X) (t : N.w165337 D u x d.y') : ∃ e : w773707 D, e.σ = d.σ ∧ e.y = d.y ∧ e.y' = x ∧
    ∀ w f f', K.J d w f f' → K.J e w f (w367446 D u w f') := by
  obtain ⟨b, w747348, w583709, w462446, -, -, w810668⟩ := v122109 (K := K) w648164 d a hx t
  obtain ⟨c, c1, c2, w915672, -, -, w905775⟩ := (w648164 D K b).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, w694113, -, -, -, w033666⟩ := (w648164 D K d).2.2.2.2.2.2.2.1 c (c2.trans w462446)
  exact ⟨e, by rw [e1, c1, w747348]; rfl, e2, w694113.trans (w915672.trans w583709), fun w f f' h =>
    w033666 w _ _ _ h ((w905775 w _ _).1 (w810668 w f' (w499379 w648164 h) _ .rfl))⟩
include cn w040329
theorem pre (d : w773707 D) {a : w427199 D.n ℚ} (r : w379299 D (w343542 a)) (hx : x ∈ D.X) (t : d.y = w343542 a *ᵥ x) : ∃ e : w773707 D, e.σ = d.σ ∧ e.y = x ∧
    e.y' = d.y' ∧ e.h = d.h * v083616 D a ∧ K.lam e = K.lam d ∧ ∀ w f f', K.J d w f f' → K.J e w (v276258 D (w343542 a) w f) f' := by
  obtain ⟨b, w747348, w583709, w462446, w810668, w623347, w355749⟩ := v122109 (K := K) w648164 d (w990965 r) hx (((cn D).2.1 _ r).2 x hx)
  obtain ⟨e, e1, e2, w694113, w033666, -, w574061, w727708⟩ := (w648164 D K b).2.2.2.2.2.2.2.1 d (t.trans w462446.symm)
  refine ⟨e, by rw [e1, w747348]; rfl, e2.trans w583709, w694113, ?_, by rw [w574061, w623347, map_one, one_mul], fun w f f' h => w727708 w _ _ _
    (w355749 w f (t ▸ ((w648164 D K d).2.2.2.1 w f f' h).1) _ (eventually_nhdsWithin_of_forall fun y hy => (w387397 (K := K) cn w040329 r hy).symm)) h⟩
  rw [w033666, w810668]
  exact congrArg _ (Matrix.ext fun i j => (congrArg d.σ (ofReal_ratCast _)).trans ((map_ratCast _ _).trans (ofReal_ratCast _).symm))
theorem w881442 {a : w427199 D.n ℚ} (r : w379299 D (w343542 a)) (s : d.σ = c.σ) (t : d.y = w343542 a *ᵥ c.y) : N.v298013 D (d.h * v083616 D a * c.h⁻¹) ∧
    N.w165337 D (d.h * v083616 D a * c.h⁻¹) c.y' d.y' ∧ ∀ w f f' φ, K.lam d ^ w = K.lam c ^ w → K.J d w f f' →
      K.J c w (v276258 D (w343542 a) w f) φ → φ =ᶠ[𝓝[D.X] c.y'] w367446 D (d.h * v083616 D a * c.h⁻¹) w f' := by
  obtain ⟨b, w747348, w583709, w462446, w810668, w623347, w355749⟩ := pre (K := K) cn w040329 w648164 d r c.ok.1 t
  obtain ⟨i, w674330, w399631, w514551, w532452, w760360, w852352⟩ := (w648164 D K c).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, w694113, w033666, -, w574061, w727708⟩ := (w648164 D K i).2.2.2.2.2.2.2.1 b (w583709.trans w514551.symm)
  obtain ⟨w802905, w538570⟩ := (w648164 D K e).2.2.2.2.2.2.2.2.1 (by rw [e1, w674330, w747348, s]; exact c.σ.symm_trans_self)
  have w179563 := e.ok.2.2.1
  rw [w033666, w810668, w532452, w747348, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _] at w802905 w538570 w179563
  rw [e2, w694113, w399631, w462446] at w802905 w538570
  refine ⟨w179563, w802905, fun w f f' φ l h h' => ?_⟩
  have := ((w538570 w φ f').1 (w727708 w _ _ _ ((w852352 w _ _).1 h') (w355749 w f f' h))).2
  rwa [w574061, w623347, w747348, s, mul_pow, l, ← mul_pow, w760360, one_pow, one_smul] at this

include w109143
theorem w609940 (f670928 : w612598) (w720830 : w348088) (el : w159209) (fx : w719271) (w979629 : w291498) (rk : w094337) (w925231 : w846882) (w583709 : w560928) (w504903 : w432984) (ar : w229028) : w792173 := by
  intro D K k r θ B p cm
  classical
  obtain ⟨ρ, S, d, n0, T⟩ := w504903 D K k r θ B p cm
  obtain ⟨ρ', n1, w570428⟩ := exists_between n0
  obtain ⟨o', m', w069996, cp, -⟩ := w583709 D p cm.1 ρ'
  obtain ⟨C, c1, c2, w915672⟩ := cp ρ w570428
  have o := (w583709 D p cm.1 ρ).1
  have w821791 := (m' n1).1
  have w592866 := c2.trans w915672
  obtain ⟨e, he, w986238, -, -⟩ := f670928 D
  have w425014 : ∀ {g}, w872068 D g → w379299 D (w343542 g) := fun a => ((el D).2.1 _ a).2.1
  have w575353 : ∀ i, w879198 D k (θ · i) := fun i => ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
    rintro _ ⟨γ, h, rfl⟩
    refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
    have := (w240050.K.w692588 cn (w240050.K.w818455 cn h) y.2).1
    rwa [show (w656176 ℝ γ).map ofReal = w964983.v930430 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at this)⟩
  have w398963 : ∀ {w f g}, k ∣ w → w879198 D w f → w872068 D g → w879198 D w (v276258 D (w343542 g) w f) := fun ⟨j, e⟩ h a => by
    subst e; exact ((rk D K k r θ B).1 j _).1 h _ a
  have hl : ∀ {w f}, k ∣ w → w879198 D w f → ∀ᶠ σ in w962180, ∀ x ∈ w283160 D p ρ, w608761 D (S σ w f) x := fun {w f} ⟨j, e⟩ h => by
    subst e
    exact (T.all Unit (fun _ => j) (fun _ => f) fun _ => h).mono fun σ a x hx => (a x hx).elim fun c b => b.1.2.1 ▸ w499379 w648164 (b.2 ())
  have ty : ∀ q ∈ w283160 D p ρ', Tendsto (fun σ => (d q σ).y') w962180 (𝓝[D.X] q) := fun q m =>
    tendsto_nhdsWithin_iff.2 ⟨(T.w086941 q (w592866 m)).2.1, .of_forall fun σ => (d q σ).ok.2.1⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : w427199 D.n ℚ → w295602 D.n ℝ → (ℂ ≃+* ℂ) → w427199 D.n ℂ, ∀ g q σ, (d (w343542 g *ᵥ q) σ).h * v083616 D g * (d q σ).h⁻¹ = μ g q σ :=
    ⟨_, fun _ _ _ => rfl⟩
  have t0 : ∀ g, w872068 D g → ∀ q ∈ w283160 D p ρ', w343542 g *ᵥ q ∈ w283160 D p ρ' → Tendsto (μ g q) w962180 (𝓝 (v083616 D g)) ∧
      (∀ᶠ σ in w962180, N.v298013 D (μ g q σ) ∧ N.w165337 D (μ g q σ) (d q σ).y' (d (w343542 g *ᵥ q) σ).y') ∧ ∀ w f, k ∣ w → w879198 D w f → ∀ᶠ σ in w962180,
        S σ w (v276258 D (w343542 g) w f) =ᶠ[𝓝[D.X] (d q σ).y'] w367446 D (μ g q σ) w (S σ w f) := fun g a q m m₁ => by
    have A := ((T.w086941 q (w592866 m)).1.and (T.w086941 _ (w592866 m₁)).1).mono fun σ b => And.intro (b.2.2.2.trans b.1.2.2.symm)
      (w881442 (K := K) cn w040329 w648164 (w425014 a) (b.2.1.trans b.1.1.symm) (b.2.2.1.trans (congrArg _ b.1.2.1.symm)))
    have := ((T.w086941 _ (w592866 m₁)).2.2.1.mul_const (v083616 D g)).mul (w925456.w775520 (T.w086941 q (w592866 m)).2.2.1)
    simp only [hμ, one_mul, mul_one] at A this
    exact ⟨this, A.mono fun σ b => ⟨b.2.1, b.2.2.1⟩, fun w f w456038 w475049 => (A.and (((T.w086941 _ (w592866 m₁)).2.2.2.1 w f w456038 w475049).and
      ((T.w086941 q (w592866 m)).2.2.2.1 w _ w456038 (w398963 w456038 w475049 a)))).mono fun σ b => b.1.2.2.2 w f _ _ (by
        obtain ⟨j, rfl⟩ := w456038; rw [pow_mul, pow_mul, b.1.1]) b.2.1 b.2.2⟩
  have t1 : ∀ g, w872068 D g → w343542 g *ᵥ p ∈ w283160 D p ρ' → ∀ O ∈ 𝓝[D.X] (w343542 g *ᵥ p), ∀ q ∈ w283160 D p ρ', w343542 g *ᵥ q ∈ w283160 D p ρ' → ∀ᶠ σ in w962180,
      ∀ᶠ x in 𝓝[D.X] p, (N.w165337 D (μ g q σ) x (v481252 D (μ g q σ) x) ∧ v481252 D (μ g q σ) x ∈ O) ∧
        ∀ i, S σ k (v276258 D (w343542 g) k (θ · i)) x = w367446 D (μ g q σ) k (S σ k (θ · i)) x := fun g a mp O hO q m m₁ => by
    have w344810 := ((cn D).2.1 _ (w425014 a)).1
    have w032096 : ∀ x, (w343542 g)⁻¹ *ᵥ w343542 g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ (w425014 a).1.1, one_mulVec]
    have w018320 := (w583709 D _ (w344810.2 p cm.1) ρ').1
    have pc := (w925231 D p cm.1).2.2.1 _ (w344810.2 p cm.1) ρ'
    rw [← w069996 _ w344810] at w018320 pc
    have w807116 : v522024 D (w283160 D p ρ' ∩ (w343542 g)⁻¹.mulVec '' w283160 D p ρ') := fun x b => ⟨(o' x b.1).1, inter_mem (o' x b.1).2 (w018320 x b.2).2⟩
    obtain ⟨u1, w780697, w991243⟩ := t0 g a q m m₁
    filter_upwards [w780697, eventually_all.2 fun i => w991243 k _ dvd_rfl (w575353 i), eventually_all.2 fun i => hl dvd_rfl (w575353 i),
      eventually_all.2 fun i => hl dvd_rfl (w398963 dvd_rfl (w575353 i) a), (ty q m).eventually (w807116 q ⟨m, _, m₁, w032096 q⟩).2,
      u1.eventually (w583440 (K := K) cn w040329 (w425014 a) (c1.image (continuous_const.matrix_mulVec continuous_id (A := fun _ => (w343542 g)⁻¹)))
        (by rintro _ ⟨x, b, rfl⟩; exact w344810.2 x (w915672 b).1) o (by
          rintro _ ⟨x, b, rfl⟩
          show w343542 g *ᵥ (w343542 g)⁻¹ *ᵥ x ∈ _
          rw [mulVec_mulVec, mul_nonsing_inv _ (w425014 a).1.1, one_mulVec]; exact w915672 b)),
      u1.eventually ((w040329 D K _ (w990965 (w425014 a)) p cm.1 _ (((cn D).2.1 _ (w425014 a)).2 p cm.1)).2.1 O hO).curry] with σ v1 v2 v3 w490815 w269817 v6 w623771
    filter_upwards [w623771, (w807116 p ⟨w821791, _, mp, w032096 p⟩).2] with x w247127 w187560
    refine ⟨w247127 v1.1, fun i => (w979629 D _).2.2 _ _ w807116 pc (fun y b => ⟨w490815 i y (w592866 b.1), ?_⟩) _ w269817 (v2 i) w187560⟩
    have := v6 v1.1 y (Set.image_mono c2 b.2)
    exact ((w040329 D K _ v1.1 y b.1.1 _ this.1).2.2.2 k _ (v3 i _ this.2)).1
  have t2 : ∀ g, w872068 D g → ∀ q ∈ w283160 D p ρ', w343542 g *ᵥ q ∈ w283160 D p ρ' → w343542 g *ᵥ p ∈ w283160 D p ρ' → ∀ᶠ σ in w962180,
      μ g q σ * e.map ofReal = μ g p σ * e.map ofReal := fun g a q m m₁ mp => by
    obtain ⟨O, w802905, w538570⟩ := (T.w086941 _ (w592866 mp)).2.2.2.2
    filter_upwards [w538570, t1 g a mp O w802905 q m m₁, t1 g a mp O w802905 p w821791 mp, (t0 g a q m m₁).2.1, (t0 g a p w821791 mp).2.1] with σ v1 v2 v3 w490815 w269817
    have := ((w720830 D e he).2.2.2 p cm.1).2 _ (w487337 (w570534 w269817.1) w490815.1) (by
      filter_upwards [v2, v3, self_mem_nhdsWithin] with x w247127 w187560 hx
      have w630743 := pow_ne_zero k ((cn D).1 _ w490815.1 x hx _ w247127.1.1).1
      have w367541 := pow_ne_zero k ((cn D).1 _ w269817.1 x hx _ w187560.1.1).1
      refine (w354353 w109143 hx w490815.1 (w570534 w269817.1) w247127.1.1).1 ?_
      rw [v1 _ w247127.1.2 _ w187560.1.2 ⟨_, div_ne_zero w367541 w630743, funext fun i => ((div_eq_iff w367541).1 ((w187560.2 i).symm.trans (w247127.2 i))).trans (by
        rw [w367446, Pi.smul_apply, smul_eq_mul]; ring)⟩]
      exact w693290 w109143 hx w269817.1 w187560.1.1)
    rw [← mul_nonsing_inv_cancel_left (μ g p σ) (_ * _) w269817.1.1, ← mul_assoc (_⁻¹), this]
  obtain ⟨u, u1, w780697, w991243⟩ := ar D e _ w962180 (fun q σ => (d q σ).h) p he cm _ (o' p w821791).2 (fun _ b => b.1) (fun q m =>
    ⟨(T.w086941 q (w592866 m)).2.2.1, by
      filter_upwards [(T.w086941 q (w592866 m)).1, (mem_inf_of_left (mem_principal_self _) : ∀ᶠ σ in w962180, ∀ z, IsAlgebraic ℚ z → σ z = z)] with σ a b
      exact ⟨(d q σ).ok.2.2.1, (w720830 D e he).2.2.1 _ fun i j => a.1.symm ▸ b _ (w986238 i j).algebraMap⟩⟩) (by simpa only [hμ] using t2)
  simp only [hμ] at w991243
  have w823203 : ∀ q ∈ w283160 D p ρ', D.w296332 q → ∀ᶠ σ in w962180, N.w165337 D (u σ) q (d q σ).y' := fun q m c => by
    have e0 := (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 p (one_mulVec p)).eventually
      (eventually_nhdsWithin_iff.1 (o' p w821791).2)).eventually_nhds
    obtain ⟨t, w748634, w874698⟩ := (((((w986255 (ad D.L ℝ q)).tendsto' 0 1 (by rw [zero_smul, NormedSpace.exp_zero])).eventually
      e0).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [← w758509] at w748634
    obtain ⟨O, w802905, w538570⟩ := fx D q c.1 t fun z => by
      have := congrArg Complex.im z
      rw [Complex.exp_ofReal_mul_I_im] at this
      exact (_root_.Real.sin_pos_of_pos_of_le_one w874698.1 w874698.2).ne' this
    obtain ⟨_, ⟨d1, w531433⟩, δ, ⟨-, -, d2, d3, -⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 q c).2.2 t) _ ((w538570 O w802905).and w748634)
    obtain ⟨z, -, -, hz⟩ := d1 (w425014 d2).1
    replace w531433 := w531433 ((w425014 d2).2 p cm.1)
    have k := (t0 δ d2 q m (d3.symm ▸ m)).2.1
    rw [d3] at k
    filter_upwards [w780697, w991243 δ d2 (o' _ w531433).2, t2 δ d2 q m (d3.symm ▸ m) w531433, k, ((w925456.w775520 u1).prodMk (ty q m)).eventually
      ((w040329 D K 1 ⟨by simp, by simp⟩ q c.1 q (w932147 c.1)).2.1 O w802905)] with σ v1 v2 v3 w490815 w269817
    obtain ⟨w247127, w187560⟩ := w269817 (w570534 v1.1)
    have w850106 := w693290 w109143 (d q σ).ok.2.1 (w570534 v1.1) w247127
    rw [nonsing_inv_nonsing_inv _ v1.1.1] at w850106
    have w392929 := (w354353 w109143 w247127.1 (w990965 (w425014 d2)) v1.1 (((cn D).2.1 _ (w425014 d2)).2 _ w247127.1)).2 (w141565 he (by
      rw [mul_assoc, v1.2, ← mul_assoc, v3, mul_assoc, ← v1.2, ← mul_assoc]; exact v2) w247127.1 ((w354353 w109143 w247127.1 v1.1 w490815.1 w850106).1 w490815.2))
    have w705478 := (w040329 D K _ (w570534 v1.1) _ (d q σ).ok.2.1 _ (w693290 w109143 ((w425014 d2).2 _ w247127.1) v1.1 w392929)).1
    rwa [(hz _ w187560 w705478.symm).trans (hz q (mem_of_mem_nhdsWithin c.1 w802905) d3).symm] at w850106
  have w026888 : ∀ᶠ σ in w962180, ∀ x ∈ w283160 D p ρ', N.w165337 D (u σ) x (v481252 D (u σ) x) ∧ v481252 D (u σ) x ∈ w283160 D p ρ := by
    have := w583440 (K := K) (g := 1) cn w040329 ⟨⟨by simp, by simp⟩, by simp⟩ c1 (fun _ b => (w915672 b).1) o fun x b => (one_mulVec x).symm ▸ w915672 b
    rw [Matrix.map_one _ ofReal_zero ofReal_one] at this
    exact ((u1.eventually this).and w780697).mono fun σ b x hx => b.1 b.2.1 x (c2 hx)
  have w748634 : ∀ g, w872068 D g → w343542 g *ᵥ p ∈ w283160 D p ρ' → ∀ w f, k ∣ w → w879198 D w f → ∀ᶠ σ in w962180, ∀ c : w773707 D, c.y' = p →
      (∀ w f f', K.J (d p σ) w f f' → K.J c w f (w367446 D (u σ) w f')) →
      K.J c w (v276258 D (w343542 g) w f) (v276258 D (w343542 g) w (w367446 D (u σ) w (S σ w f))) := fun g a m w f w456038 w475049 => by
    filter_upwards [w780697, w991243 g a (o' _ m).2, w026888, w823203 p w821791 cm, (t0 g a p w821791 m).2.1, (t0 g a p w821791 m).2.2 w f w456038 w475049,
      (T.w086941 p (w592866 w821791)).2.2.2.1 w _ w456038 (w398963 w456038 w475049 a)] with σ v1 v2 v3 w490815 w269817 v6 w623771 c c1 c2
    rw [w145165 w648164 (c2 _ _ _ w623771), c1]
    filter_upwards [w954094 (K := K) w040329 v1.1 cm.1 w490815 (v6.and (w954094 (K := K) w040329 w269817.1 w490815.1 w269817.2 (.of_forall fun _ => trivial))),
      ((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin (w425014 a).2).eventually (o' _ m).2,
      self_mem_nhdsWithin] with x w247127 w187560 hx
    have := ((w720830 D e he).2.2.2 x hx).1 _ _ v2
    rw [← w387397 (K := K) cn w040329 (w425014 a) hx, w530943 (K := K) cn w109143 w040329 hx (w990965 (w425014 a)) v1.1 (((cn D).2.1 _ (w425014 a)).2 x hx) (v3 _ w187560).1, w367446,
      w247127.2.1, ← w367446, w530943 (K := K) cn w109143 w040329 hx v1.1 w269817.1 w247127.1 w247127.2.2.1, w367446, w367446, this.1, this.2]
    rfl
  refine ⟨_, (o' p w821791).2, fun ι _ j f 𝒢 hf fg hg Q w705934 w733864 hq => ?_⟩
  have iq : ∀ q ∈ insert p Q, q ∈ w283160 D p ρ' ∧ D.w296332 q := Set.forall_mem_insert.2 ⟨⟨w821791, cm⟩, fun q b => ⟨w705934 b, hq q b⟩⟩
  filter_upwards [w780697, w026888, T.all ι j f hf, (eventually_all_finite (w733864.insert p)).2 fun q b => ((w823203 q (iq q b).1 (iq q b).2).and
      (T.w086941 q (w592866 (iq q b).1)).1).and ((eventually_all.2 fun i => (T.w086941 q (w592866 (iq q b).1)).2.2.2.1 k _ dvd_rfl (w575353 i)).and
        (eventually_all.2 fun i => (T.w086941 q (w592866 (iq q b).1)).2.2.2.1 _ _ (dvd_mul_right k _) (hf i))),
    (eventually_all_finite fg).2 fun g b => (eventually_all.2 fun i => w748634 g (hg g b).1 (hg g b).2 k _ dvd_rfl (w575353 i)).and
      (eventually_all.2 fun i => w748634 g (hg g b).1 (hg g b).2 _ _ (dvd_mul_right k _) (hf i))] with σ v1 v2 v3 w490815 w269817
  refine ⟨fun y i => w367446 D (u σ) k (S σ k (θ · i)) y, fun i => w367446 D (u σ) (k * j i) (S σ (k * j i) (f i)), fun x hx => ?_⟩
  by_cases b : x ∈ insert p Q
  · obtain ⟨⟨w247127, w187560, w850106, -⟩, w392929, w705478⟩ := w490815 x b
    obtain ⟨c, w456038, w475049, w303567, w824431⟩ := post (K := K) w648164 (d x σ) v1.1 hx.1 w247127
    refine ⟨c, ⟨w456038.trans w187560, w303567, fun i => w824431 _ _ _ (w392929 i)⟩, fun _ => w475049.trans w850106, fun i => w824431 _ _ _ (w705478 i), ?_⟩
    rintro rfl g a
    exact ⟨fun i => (w269817 g a).1 i c w303567 w824431, fun i => (w269817 g a).2 i c w303567 w824431⟩
  · obtain ⟨a, ⟨a1, a2, a3⟩, w560602⟩ := v3 _ (v2 x hx).2
    obtain ⟨c, c1, -, w915672, w905775⟩ := post (K := K) w648164 a v1.1 hx.1 (a2.symm ▸ (v2 x hx).1)
    exact ⟨c, ⟨c1.trans a1, w915672, fun i => w905775 _ _ _ (a3 i)⟩, fun z => absurd (.inr z) b, fun i => w905775 _ _ _ (w560602 i),
      fun z => absurd (.inl z) b⟩

end w581521.w240050.w497653
