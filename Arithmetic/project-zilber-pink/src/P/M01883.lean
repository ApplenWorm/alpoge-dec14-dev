import P.M90681
import P.M86607
import P.M09601
import P.M43434
import P.M24898
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w579530
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846 MvPowerSeries
open Lie (v298013)
open Ideal (mem_span_singleton)
def w435627 : Prop := w786381 (w185926 := (w399838.Y.v836415 23)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {L a U _} I =>
  (∀ ψ, w933418.Lift a ψ → IsUnit (w644965 e.H e.μ ((e.Φ a ψ).map I.x))) ∧ ∀ n ∈ v885827 p e.H e.μ e.w836620 N, ∀ a' ∈ e.𝒜 L, ∀ κ (z : U.S →+* e.W) x' g θ,
    v298013 e.H.L g → w754265 N a' κ (z.comp I.x) x' (g * n * I.e.map z) → U.w213904 z θ → ∃ y, ∃ k : w427199 e.s.N (w380013.w413510 e.s.m e.W), constantCoeff.comp y = x' ∧ k.map constantCoeff = g ∧
      v298013 e.H.L k ∧ w925180 e.H e.μ (k * n.map C * I.e.map θ) ∧ w559729 a a' (θ.comp I.x) y (k * n.map C * I.e.map θ)
theorem w170241 (w : w460388) (w603763 : w300258) (w410163 : w258687) (w646542 : w560377) (h : w915090) (w292559 : w181655) (fb : w010274) (cm : w367044) (lw : w726845) (w356495 : w303756) (nb : w886833) (ty : w372996)
    (nat : w123242) (w656176 : w186554) (w022064 : w526299) : w435627 := w581521.w380013.w786381.up ( w400162 (w575629 w646542) <| w400162 h <| w400162 w292559 <| w400162 (w575629 (w901604 fb)) <| w400162 (w575629 (w901604 cm)) <|
    w400162 (w575629 (w901604 lw)) <| w400162 (w575629 (w901604 w356495)) <| w400162 (w575629 (w901604 nb)) <| w400162 (w575629 (w901604 (w990750.w422338 ty nat w656176))) <| w400162 w022064 <|
    w844077 fun D C p _ e _ h3 _ ⟨E₀, w022064⟩ _ K _ nb _ w356495 _ lw _ cm _ fb _ w292559 _ h _ w646542 N M c a m U φ I l _ => by
  obtain ⟨-, w857491, -, w811440, -⟩ := w.2 p e.toLoc
  have ok := ((w292559 _ a m).2 _ l).1
  obtain ⟨⟨⟨u, w109143⟩, -⟩, w621253, w514551, G, w723107, g2⟩ := I.fr
  refine ⟨fun ψ k => ?_, fun n hn a' m' κ z x' g θ w412269 ⟨α, y, o, t⟩ ⟨x1, w838305, _⟩ => ?_⟩
  · obtain ⟨v, v1, -, v2⟩ := I.ok.2.2
    exact h _ a m _ _ _ G ψ U.pad I.ok.1.pad.2 k ⟨φ, l, w723107⟩ (w685102 (w725154 e.tow681938) U.pad.1
      ((fb _ _ _ ok _ _ _ U.pad I.ok.1.pad.2).2 G w723107).1 (w466390 u w621253 (v2 ▸ w318516 (w885129 _) fun i j q => by_contra fun r =>
        q.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (v1.2 i j r).2))) g2))
  subst w838305
  obtain ⟨⟨φ', l'⟩, k'⟩ := w292559 _ a' m'
  have w594483 := (k' _ l').1
  obtain ⟨⟨ψ, pl, -⟩, w384715, pd, -⟩ := w603763 p e.s.m e.W e.w836620 v387606 w857491 w811440
  replace w384715 := w384715 ψ pl
  have cc := w037702 w603763 v387606 pl
  obtain ⟨⟨Gc, gc, -⟩, -⟩ := fb _ _ _ I.ok.1 _ ψ θ pd w384715
  obtain ⟨⟨w950745, ga, -⟩, -⟩ := fb _ _ _ ok _ ψ (θ.comp I.x) pd w384715
  obtain ⟨⟨G₀, w586492, -⟩, -⟩ := fb _ _ _ w594483 _ e.w836620 x' w857491 w811440
  have c1 := cm _ _ _ I.ok.1 _ _ _ _ ⊤ I.x I.e⁻¹ G ok (fun i => w266029 u (w514551 _)) w723107 (w832757 u g2) ψ θ Gc w950745 pd w384715 gc ga
  have ae := w179757 (v599770 ⟨u, w109143⟩) θ
  rw [w769529 (w141970 u)] at c1
  replace c1 := w832757 (w860305 ae).1.1 c1
  rw [nonsing_inv_nonsing_inv _ (w433939 ae)] at c1
  obtain ⟨G', wn, c2⟩ := (lw _ _ _ ok _ rfl _ U (w788783 w _) w811440 _ I _ ψ θ Gc pd w384715 gc).2 N (Nat.lt_succ_self _) n hn
  rw [x1] at c2
  replace c2 := w051461 c1 c2
  obtain ⟨un, fn⟩ := w646542.2.2 N n hn
  have w316179 := w262505 un (w275190 (w179757 ae constantCoeff))
  obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, w694113, ⟨a1, a2, a3⟩, w747348, w583709, w462446⟩ := w328107 w022064 c m m' o t
  obtain rfl : constantCoeff.comp (θ.comp I.x) = x₀ := RingHom.ext fun f => w671525 _ (DFunLike.congr_fun e1 f)
  obtain rfl : x' = x₁ := RingHom.ext fun f => w671525 _ (DFunLike.congr_fun e2 f)
  replace w694113 : g * (n * (I.e.map θ).map constantCoeff) = _ := (mul_assoc _ _ _).symm.trans (Matrix.map_injective (w671525 e.toLoc) w694113)
  have w915672 := w051461 (w051461 (a3 _ ⟨_, l, w529939 ga cc⟩) (w642749 (N := N) (ν := ν) hr)) (w832757 w747348.1 (w462446 _ ⟨_, l', w586492⟩))
  have fg : w925180 e.H e.μ g := w304167 (w318516 fn (w384863 (w384863 w621253 θ) _)) (w499337 w857491.1 w316179) (by
    obtain ⟨r, rfl⟩ := w300525 hr.1
    rw [w694113]; exact w318516 (v165967 w583709 (w141970 w747348.1)) (w318516 (w318516 (w885129 _) (w885129 _)) a2))
  have w905775 : w697109 e.w836620 (G'.map constantCoeff) G₀ g := w165959 w857491.1 w316179 (by
    have := w957214 c2 cc
    rw [Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _] at this
    rw [← w694113] at w915672
    rw [mul_assoc, w915672, mul_assoc, this, Matrix.map_mul, mul_assoc])
  haveI := (w788783 w e.toLoc).2.2.1
  obtain ⟨⟨y, k⟩, ⟨w456038, w475049, ⟨G₁, g₁, w383179⟩, Y, t1, t2⟩, -⟩ := w356495 _ _ _ w594483 _ _ _ ψ x' G₀ G' g⁻¹ pl inferInstance w586492 wn (w860305 (v599770 w412269))
    (w832757 w412269.1 w905775)
  have pp := w990750.w612098 v387606 h3 w857491
  have w450000 := w179757 w456038 constantCoeff
  obtain rfl : x' = constantCoeff.comp y := K.w199536 w594483 pp t1.1 t1 (by
    rw [← nonsing_inv_mul_cancel_left _ Y (w433939 w450000), t2]; exact w318516 (v165967 (w384863 w475049 _) (w433939 w450000)) (v165967 fg (w141970 w412269.1)))
  rw [(K.ty _ _ _ w594483 _ _ _ _ _ pp t1.1).1.unique t1 (K.v122109 w594483 pp _), mul_one] at t2
  refine ⟨y, k⁻¹, rfl, by rw [w769529 (w433939 w456038), t2, nonsing_inv_nonsing_inv _ (w141970 w412269.1)], (w860305 w456038).1,
    w318516 (w318516 (v165967 w475049 (w433939 w456038)) (w384863 fn _)) (w384863 w621253 _), fun _ _ d => ?_⟩
  rw [mul_assoc]
  exact nb _ _ _ ok _ _ _ _ ⊤ _ _ ψ _ y w950745 G₁ _ w594483 pl ga g₁ (w051461 c2 (w832757 w456038.1.1 w383179)) d fun r =>
    DFunLike.congr_fun x1 r ▸ w614456 (w788783 w _) w410163 θ pd.2.toIsHausdorff d r)
theorem w591932 (w : w460388) (w603763 : w300258) (w910061 : w748115) (e1 : w842124) (e2 : w914625) (w410163 : w258687) (w430807 : w703814) (ga : w485410) (w646542 : w560377) (ty : w372996) (nat : w123242) (w656176 : w186554)
    (w059037 : w766973) (w087246 : w328214) (w105579 : w435627) : w467560 := w581521.w380013.w786381.up ( w400162 (w575629 w646542) <| w400162 (w575629 (w901604 (w990750.w422338 ty nat w656176))) <| w400162 w059037 <| w400162 w087246 <| w400162 w105579 <|
    w844077 fun D C p _ e _ h3 _ w105579 _ w087246 _ w059037 _ K _ w646542 N M c a m U φ I l nb w293545 n hn => by
  obtain ⟨-, w857491, -, w811440, -⟩ := w.2 p e.toLoc
  have w788783 := w788783 w e.toLoc
  have pd := (w603763 p e.s.m e.W e.w836620 v387606 w857491 w811440).2.2.1
  obtain ⟨a', m', κ, w753216, w807418⟩ := w087246 N M c a m U φ I l nb w293545 n hn
  obtain ⟨hs, w105579⟩ := w105579 N M c a m U φ I l nb
  obtain ⟨P, p0, w059037⟩ := w059037 M c a m a' m' N κ
  haveI := (e.w369873.phi _ a m).1
  obtain ⟨h, V, π, y, h0, hπ, ga⟩ := ga p _ _ U w788783 w293545 (P.map I.x) ((Polynomial.map_ne_zero_iff
    (w992154 (w199640 w788783 w293545 nb.1 a.w368920) ⟨a.w589363, a.w619158⟩ U.pad.1)).2 p0)
  obtain ⟨T, τ, ρ, hτ, -, w144581⟩ := w514506 w788783 w910061 w410163 (ι := Fin e.s.m ⊕ Fin e.s.N × Fin e.s.N) (fun _ => V) (fun _ => π) (fun _ => hπ) .univ
  obtain ⟨B, _, i, x', w747348, w583709, -, w810668⟩ := w910061 p _ a'.R T.S _ v387606 ⟨a'.w589363, a'.w619158⟩ (w278648 a'.w368920)
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => ρ (.inl j) (Finset.mem_univ _) y) T.pad.1
  obtain ⟨s, ε, V', π', c1, c2⟩ := w378500 w788783 e1 (T.up i w747348 w583709)
  let 𝒮 := fun (V : w110935 e) (π : U.S →+* V.S) (x' : a'.R →+* V.S) (Γ : w427199 e.s.N V.S) => {z : V.S →+* e.W | ∃ θ k, V.w213904 z θ ∧ v298013 e.H.L k ∧
    Γ.map θ = k * n.map MvPowerSeries.C * (I.e.map π).map θ ∧ w559729 a a' (θ.comp (π.comp I.x)) (θ.comp x') (Γ.map θ) ∧
    w754265 N a' κ (z.comp (π.comp I.x)) (z.comp x') (Γ.map z)}
  have fin : ∀ V π x' Γ, w954675 U V π → V.w806956 → V.w962158 (𝒮 V π x' Γ) → ∃ g, w681938 N a' κ I n V π x' g := fun V π x' Γ hm d u => by
    obtain ⟨z, z0, θ, k, x1, w075445, w838305, w862646, -⟩ := w952436 d u
    have st := w191749 w788783 e2 d z0 x1
    have inj := w992154 st V.pad pd.1
    obtain ⟨Y, hY⟩ := (w262505 (w049925 (w646542.2.2 N n hn).1 V.j) (w275190 (w179757 (v599770 I.fr.1.1) π))).2.1
    rw [← x1.1, RingHom.coe_comp, ← Matrix.map_map, mul_assoc, ← Matrix.map_mul] at w838305
    have e : (Γ * Y).map θ = (p : w380013.w413510 e.s.m e.W) ^ (2 * (2 * N + 0)) • k := by
      rw [Matrix.map_mul, w838305, mul_assoc, ← Matrix.map_mul, hY, Matrix.map_smul' _ _ _ (map_mul θ),
        Matrix.map_one _ (map_zero θ) (map_one θ), mul_smul_comm, mul_one, map_pow, map_natCast]
    choose g hg using fun i j => w054314 st pd.1 _ ((Γ * Y) i j) ⟨_, congrFun₂ e i j⟩
    obtain rfl : (of g).map θ = k := Matrix.ext fun i j => (pd.1.pow _).1 (by
      have := congrFun₂ e i j
      rwa [map_apply, hg, map_mul, map_pow, map_natCast] at this)
    rw [← Matrix.map_mul, ← mul_assoc] at w838305
    obtain rfl := Matrix.map_injective inj w838305
    refine ⟨of g, m', w753216, hm, w329596 (K.w113447 _ _ V.pad.2 (Ideal.mem_span_singleton_self _)) inj w075445, ⟨nb.pull hm, fun ψ r => ?_⟩,
      u.mono fun z _ ⟨_, _, _, _, _, _, o⟩ => o, fun φ φ' d => ?_⟩
    · rw [RingHom.coe_comp, ← Matrix.map_map, w303627]; exact (hs ψ r).map π
    · obtain ⟨d', k⟩ := w689368 w788783 w410163 θ pd.2.toIsHausdorff w442963.v592540 (fun i l => by
        rw [x1.2.2, map_add, w442963.w277546, zero_add]
        show pderiv i (X l) = _
        simp [pderiv_X, Pi.single_apply, eq_comm]) d
      exact w174811 inj k (w862646 φ φ' d')
  have hm : ∀ j, w954675 U (V' j) ((π' j).comp (i.comp τ)) := fun j => (hτ.comp (T := T.up i w747348 w583709) ⟨rfl, fun _ => rfl⟩).comp (c2 j).1
  obtain ⟨j, u⟩ := w546767 w293545 (w027390 w788783 w293545 w807418 h0) (fun j => (·.comp ((π' j).comp (i.comp τ))) '' 𝒮 (V' j) ((π' j).comp (i.comp τ))
    ((π' j).comp x') (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y)))) fun z z0 ⟨⟨x₀, g, w412269, o⟩, w210557⟩ => by
    obtain ⟨θ, x1, -⟩ := (e2 p _ _ U w788783 z z0).1
    obtain ⟨Y, k, rfl, rfl, w075445, w331580, fl⟩ := w105579 n hn a' m' κ z x₀ g θ w412269 o x1
    obtain rfl := x1.2.1
    have e0 : k.map constantCoeff * n * I.e.map (constantCoeff.comp θ) = (k * n.map MvPowerSeries.C * I.e.map θ).map constantCoeff := by
      rw [Matrix.map_mul, Matrix.map_mul, show (n.map MvPowerSeries.C).map constantCoeff = n from Matrix.ext fun _ _ => constantCoeff_C _]
      rfl
    rw [e0] at o
    generalize hΓ : k * n.map MvPowerSeries.C * I.e.map θ = Γ at o w331580 fl
    obtain ⟨r1, r2⟩ := o.elim fun α o => o.elim fun y o => w059037 α y (θ.comp I.x) Y Γ
      (fun j => ⟨_, (congrArg θ (nb.1 j)).trans (x1.2.2 j)⟩) w331580 fl o.2
    choose v v1 v2 using fun j => ga _ z0 w210557 θ (Sum.elim (fun j => Y (a'.t j)) (fun j : _ × _ => Γ j.1 j.2) j) x1 (by
      rw [Polynomial.eval₂_map]; rcases j with j | j; exacts [r1 j, r2 _ _])
    obtain ⟨θ₁, rfl, t1⟩ := w144581 _ θ v pd.2 v1
    obtain ⟨θ₂, ⟨rfl, rfl⟩, -⟩ := w810668 _ θ₁ Y pd.2 (MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun j => by
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact ((DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inl j))).symm)
    obtain ⟨j, u⟩ := c1 _ (constantCoeff.comp θ₂) w857491 w788783.2.2.1
    obtain ⟨w198923, rfl⟩ := (c2 j).2.2 _ θ₂ pd.2 (isUnit_iff_constantCoeff.2 u)
    obtain rfl : (of fun r s => π' j (i (ρ (.inr (r, s)) (Finset.mem_univ _) y))).map w198923 = Γ :=
      Matrix.ext fun r s => (DFunLike.congr_fun (t1 _ _) y).trans (v2 (.inr (r, s)))
    exact ⟨j, constantCoeff.comp w198923, ⟨w198923, k, ⟨((hm j).w403562 w198923).symm.trans x1.1, rfl, fun r => (hm j).2 r ▸ x1.2.2 r⟩, w075445, hΓ.symm, fl, o⟩, rfl⟩
  obtain ⟨g, r⟩ := fin _ _ _ _ (hm j) (c2 j).2.1 (((w430807 p _ _ U w788783).2 _ _ (hm j)).2.1 _ (c2 j).2.1 u)
  exact ⟨_, _, _, _, _, g, r, (c2 j).2.1⟩)
theorem w610005 (w : w460388) (rel : w476069.w537828) (w603763 : w300258) (w910061 : w748115) (e1 : w842124) (e2 : w914625) (w410163 : w258687) (w430807 : w703814) (ga : w485410) (ty : w372996) (nat : w123242)
    (w656176 : w186554) (fb : w010274) (w356495 : w303756) (nb : w886833) (w292559 : w181655) (w779923 : w843167) (cm : w367044) (lw : w726845) (w059037 : w766973) (w022064 : w526299) (w583643 : w197801) : w467560 :=
  w591932 w w603763 w910061 e1 e2 w410163 w430807 ga (w123828 w rel) ty nat w656176 w059037 (w723107 w (w123828 w rel) w022064 w583643 w779923)
    (w170241 w w603763 w410163 (w123828 w rel) (w898440 ty w292559) w292559 fb cm lw w356495 nb ty nat w656176 w022064)
end w581521.w556393.w579530
