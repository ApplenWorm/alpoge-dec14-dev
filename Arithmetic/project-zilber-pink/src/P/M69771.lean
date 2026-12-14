import P.M93594
import P.M86607
import P.M82113
import P.M91968
import P.M31920
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 K A MvPowerSeries
open w933418 (w289150)
section
variable {n l p : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : w427199 n A}
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q : w300491 e} {η : w427199 D.n (w119390 p)} {Λ : w476069.v574918 e.l}
  {c c' : w289150 e.w C e.s 3} {h h' b b' g : w427199 e.s.N e.K} {k k' : w427199 e.s.N ℂ} {G G' j : w427199 e.s.N e.W} {Y : w427199 e.s.N e.w.V}
variable (E : w199358 e)
include E
omit E
variable (ty : w372996) (nat : w123242) (w656176 : w186554) (fb : w010274) (w109143 : w476069.w271660) (w644784 : w460388) (red : w450873)
include ty nat w656176 fb w109143 w644784 red
theorem w039681 : w030203 := fun D C g s => (w138531 ty nat w656176 fb w109143 w644784 red D C g s).v817128 fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := w153213 n
    refine ⟨w041526 (w178935 E.v371353 n.1) ((E.w844159 (v014755 u.1) t).2.symm ▸ v) u (t.symm E.v K (v014755 u.1)), fun S w => w.elim (E.trans n) (w018981 n),
      fun η i => ?_, fun g => w041526 (w384742 n.1 g).2 (by rw [mul_assoc]; exact w353656 u g) (w353656 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.v481252 n w
      exact w041526 (E.w156232 P Q n.1 η (w121368 i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.w456755 n a'
    obtain ⟨j, w630743, w367541, w030712⟩ := (E.hk P c _ _ a 1 w916645).2 _ _ _ ((w578897 P).symm ▸ w)
    have r : h⁻¹ * h' * (w321856 e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← w030712, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := w304167 w367541 (w433939 (E.v905798 (e.K.subtype.comp e.W.subtype) (w193338 w630743)).1).isRegular
      (inv_eq_right_inv r ▸ v165967 f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.w199536 E.v K (v014755 w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact w169192 E.v371353 w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.w383109 m
  have u := m.2.1
  have o := v014755 u.1
  have d := fun {g} (m : g ∈ w476069.G e.H ⊤ (⊤ : Subring e.K)) => w433939 (E.v905798 e.W.subtype m).1
  refine ⟨w041526 ?_ (by rwa [map_one, mul_one]) u (.v419109 E.v K o _), (E.w247121 m).elim fun j w => ⟨_, E.w942977.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => w309980.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact w353656 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := w506488 u
    exact w583579 (w623584 w) (w623584 w) k (w669257.v419109 (w238020 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, w630743, w⟩ := E.w702260 m i w
    exact ⟨_, w.mk, _, E.w942977.2 ⟨j, w630743, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = v940888 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.v905798 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.w383109 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, w630743, F, Y, w223984, w, t, q⟩ := E.w067924 m m' n.1
      obtain rfl : h = h' * w364621 e j * w364621 e Y := w337954 ((E.w432474 n u w.2.1 t).trans (map_mul (w292559 e) _ (w364621 e Y)).symm)
      have s := w683317 w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.v905798 (.id _) (mul_mem w630743 w223984)
      exact ⟨(E.v745273 m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.w942977.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (w433939 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, w630743, F, Y, w223984, w, t, -⟩ := E.w067924 m m' r
    have i := mul_mem w.1 ((E.v905798 (.id _) w223984).2.2 e.W.subtype)
    have s : ∀ g, w292559 e g * w292559 e (h' * w364621 e j) * w321856 e (Y.map e.ι) = w292559 e (g * (h' * w364621 e j * w364621 e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (w364621 e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.v905798 e.W.subtype i).2.1, w041526 (w384742 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (w353656 w.2.1 _) t⟩, fun g n => by
        rw [w337954 ((E.w432474 n.2 u (w353656 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.w656176 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := w496615 E.v371353 u (w078764.1 t.v269580) (w292559 e h * w321856 e Y⁻¹)
  refine ⟨Q, c, x', _, w041526 r ((E.w844159 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = w292559 e h * w321856 e Y⁻¹ * w321856 e Y from (E.w844159 o t).1.symm, mul_assoc _ (w321856 e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.v905798 e.W.subtype m.1).1.1.1.map (w292559 e)).mul ((w860305 (t.v905798 E.v K o).1).1.1.map (w321856 e))))]⟩
theorem w193738 (w588121 : w977735) (w005201 : w303756) : w649049 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w138531 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c2, -, h2⟩ := w588121 _ _ g.H g.hH.1
  obtain ⟨w915672, -, h3⟩ := w005201 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + w915672, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, w450000, rfl⟩ i ⟨j, w271445, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, w894543, w258653⟩ := E.w383109 m
  obtain ⟨k, w456038, rfl⟩ := E.w942977.1 w450000
  obtain ⟨j, w630743, rfl⟩ := E.w942977.1 w271445
  have w := w644784.2 p e.toLoc
  have w075445 := (E.v905798 (.id _) w456038).1
  have w934057 := (E.v905798 (.id _) w630743).1
  obtain ⟨n, a, o, w857491, w156992, w586492⟩ := h2 Λ p _ v387606 (by omega) (w569586 e.tow681938) _ e.w836620 _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, w860305 w934057, rfl⟩
  have cm : w697109 e.w836620 (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.v745273 m1 w258653).1.mul_left_cancel (show _ * w364621 e _ = _ * w364621 e _ by
      rw [w586492, map_mul, ← mul_assoc, w258653, map_mul, show w364621 e (k.map e.w836620) = v940888 e (w364621 e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (w433939 (E.v905798 e.W.subtype i).1), mul_assoc (h * w364621 e k),
        show (h * w364621 e k)⁻¹ * b * v940888 e (h * w364621 e k) = _ from q, map_mul, show w364621 e (w237790 p e.H e.μ e.W) = _ from w449680 _,
        mul_assoc (h * w364621 e k), mul_assoc (w364621 e j), ← mul_assoc (e.H.w857491 _ _), (w934556 (w569586 e.tow681938) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (w433939 w934057), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, w207706, w816711⟩, Y, y, w337210⟩, -⟩ := h3 ⊤ p _ v387606 (by omega) (w569586 e.tow681938) _ _ _ (v014755 u.1) _ n e.w836620 a.φ x G a.G k⁻¹ w857491
    (E.w382937 ▸ inferInstance) w894543 (o.wn.imp fun _ t => ⟨w993321 t.1, t.2⟩) (w860305 w075445) (w832757 cm (w433939 w075445))
  obtain ⟨Q, r, v⟩ := w496615 E.v371353 u (w078764.1 (E.t y).v269580) (w292559 e (h * w364621 e k) * w292559 e (w364621 e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(w156992 i).1, w857491.2.2.1 i⟩, w857491.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, w384715 u.1, w207706, w816711⟩, _, i, Q, w041526 r (by
    rwa [show w321856 e (Y.map e.ι) = w292559 e (w364621 e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from w337210, mul_assoc, ← map_mul, mul_nonsing_inv _ (w433939 w075445), map_one, mul_one]) v (E.t y), v⟩, rfl⟩
theorem w311842 (w120220 : w886833) : w700937 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w138531 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c2, -, h2⟩ := w120220 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, w156992, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, w207706, w816711⟩, h, i, P, w962180, u⟩ Z ρ z w283547 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := w644784.2 p e.toLoc
  have w075445 : w231902 e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, w855738, w457948, t, fl⟩ := T.w656176 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (w283547 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.v105279 E.v (E.K ⊤) (v014755 u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (v014755 u.1) fun i =>
    h2 Λ p _ v387606 (by omega) (w569586 e.tow681938) _ _ a o _ _ _ _ ⊤ n e.w836620 a.φ (.id _) F a.G G _ (w219399 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (w156992 i).2, pc⟩ ⟨1, K.v122109 o (w612098 v387606 E.v371353 o.pad.1) a.φ, (one_mul _).symm⟩ w207706
      (w832757 w816711 (w433939 w075445)) _ (w685942 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := w496615 E.v371353 u (w078764.1 t'.v269580) (w292559 e h * w321856 e Y⁻¹ * w321856 e (κ.map ev))
  have n' : w625294 Q U := E.trans w962180 (w041526 r (by
    rw [w769529 (w433939 w075445), w769529 (w433939 w075445)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (w433939 (w179757 w075445 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 w075445 ev)), map_mul, ← mul_assoc, (E.w844159 o t).1]) v t')
  obtain ⟨y, b, F', s, w091031, -⟩ := w506488 v
  obtain ⟨_, w289932, w145921⟩ := E.G
  have ay := t.v905798 E.v K o
  have gi := mul_mem ((E.v905798 e.W.subtype i).2.2 e.K.subtype) ((E.v905798 e.ι (E.v905798 e.ι (w289932.w305471 (map_natCast e.ι _ ▸ w145921.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have w552650 : v974137 I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (w457948 f)
  refine ⟨_, ev, _, w091031, w018981 n' s, ⟨(w018981 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (v527400 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, w400288 v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.w368920 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => w233179 _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using w552650 (.C (constantCoeff f)), fun j => by
        simp [(w156992 j).1]⟩ ⟨w233179 _, fun _ => rfl⟩) (.C x)
  · refine (v456779.1 (by simpa using Ideal.mem_span_singleton.1 (w457948 (X j)))).trans (w855738.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ w283547 i)
    rw [u, v176317]
    exact r1
  rwa [show e.C h = w292559 e h * w321856 e Y⁻¹ * w321856 e Y from (E.w844159 o t).1.symm, mul_assoc _ (w321856 e Y),
    nonsing_inv_mul_cancel_left _ _ (w433939 (E.v905798 (e.K.subtype.comp e.W.subtype) gi).1)]
end w581521.w380013.w990750
