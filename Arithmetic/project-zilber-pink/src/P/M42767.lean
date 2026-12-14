import P.M72294
import P.M86607
import P.M41125
import P.M48657
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309 w962158 w269440)
variable {D : w063846} {C : D.v410370} {p : ℕ} [hp : Fact p.Prime] {e : w579524 D C p}
variable {Y c₀ Λ} {P : w300491 e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : w508236 D.n} {r₀ c c' : ℕ}
omit hp in
theorem w420086 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    w399838.Y.w213904 ((w399838.Y.w943200 ζ).v873474 (w399838.Y.w943200 ζ')) (w399838.Y.v836415 1) w399838.Y.w943200 fun (z : ℂ) => IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  w399838.w814828.v132842 9 (w047275 h h') fun R b s => (w399838.w814828.v129527.w946273 R _ _ b s.1 s.2).imp fun _ k => ⟨k.1, w399838.w814828.w882135.w039467 k.1, k.2⟩
omit hp in
theorem w704662 : w813199 := by
  rintro S ⟨env, rec, root, w045498, grp, -, w857745, base, rat, w750611, w179563, tor, pass, w573453, theta, w008642, den, ord, -, -⟩ hb w481399 D w996693 r₀ hr h2
  obtain ⟨g, c1, ζ, w617143, env⟩ := env D w996693
  obtain ⟨w229224, ζ', hR, w020316, rec⟩ := rec D w996693
  obtain ⟨w908345, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, w209388, w574720⟩ := w420086 w617143 w020316
  obtain ⟨w234395, hY, w045498⟩ := w045498 D _ g w996693
  obtain ⟨c2, -, grp⟩ := grp D _ g w996693
  obtain ⟨w915672, -, w857745⟩ := w857745 D _ g w996693
  obtain ⟨w905775, -, base⟩ := base D _ g w996693
  obtain ⟨w383179, -, rat⟩ := rat D _ g w996693
  obtain ⟨w550517, -, w750611⟩ := w750611 D _ g w996693
  obtain ⟨w548892, -, w179563⟩ := w179563 D _ g w996693
  obtain ⟨w421463, -, tor⟩ := tor g.tow681938
  obtain ⟨w593578, hP, pass⟩ := pass D _ g w996693
  obtain ⟨w858088, -, w573453⟩ := w573453 D _ g w996693
  obtain ⟨w752463, -, ord⟩ := ord D _ g w996693
  obtain ⟨w670335, -, hb⟩ := hb D _ g w996693
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨w930378, den⟩ := den D
  have h0 : 0 < w908345 * (w593578 * w229224) := by positivity
  obtain ⟨w591178, -, w481399⟩ := w481399 r₀ _ hr.out.pos h0 D _ g w996693
  refine ⟨_, c1 + w229224 + w234395 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + w421463 + w593578 + w858088 + w752463 + w670335 + w591178 + r₀, z, h0, w209388,
    fun p v y u cp w942729 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (w574720 _ hz).1
  have G : w452882 e := fun a h => ⟨((w857745 p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : w007812 e (3 * r₀) w229224 w908345 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (w574720 _ hz).2, root p⟩
  obtain ⟨Y, w045498⟩ := w045498 p e eg (by omega)
  obtain ⟨E, b, γ, w573261, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, w305028, w449444, w550086, w173977⟩ := (w179563 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk w573261 w942729 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η w305028 w449444
  obtain ⟨w630743, w367541, w030712, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 w550086
  have wn := bs.2.2.2.2.2
  have w833695 := w750611 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, w823203⟩ := tor p e.toLoc (congrArg w837581.tow681938 eg) (by omega) b {j ^ m} (w371469 wn).1 w833695.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem w630743 m, w833695.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) w367541), Commute.pow_left w030712 m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := w922166 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, w603763⟩ := pass p e eg (by omega) _ Y w045498 ⊤ _ b γ ϱ B bs (w371469 wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := w603763.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := w573453 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (w603763.fix _ _ pp (w823203 _ (Finset.mem_singleton_self _))) (w173977.pow hm)
  have ta := ta γ (w892388 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (w593578 * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP w045498 (w903254 bs).1
    (w903254 bs).2 bs wn w603763 ha
  obtain ⟨α, β, -, -, -, -, -, -, w574061, w760360, mt', w204830, δ, d1, d2, d3, w485701⟩ := w603763.w698839 R G (by omega) hR bs.2.2.2.1 mt ta mv (w593578 * w229224)
  obtain ⟨t, ht, sp⟩ := (w008642 D _ x mt').2
  obtain ⟨θ, N, -, w507880, -, w742904⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (w618419 mt'.1.2.2 ((mt'.2 _).1 ht))
  have w321930 := w742904 1 one_pos
  rw [pow_one] at w321930
  have i0 : w036862 D _ θ := ⟨w507880.2.1, (w739145 w507880).2.1, fun z hz => (w321930.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have w609610 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (w242273 w321930.1) 1) _)
  have w807418 := fun δ N' i => den _ x θ δ N N' mt' i0 i (w739145 w507880) w609610
  have w265582 := w414273 (E := (w234395 * w593578 * (a + 1) * p ^ (w593578 * (B + 1) + 1)) ^ w752463 + N + (N + 2) ^ w930378 * p ^ (w908345 * (w593578 * w229224)) +
      ((N + 2) ^ w930378 + (w908345 * (w593578 * w229224) + 1) * (f * w229224)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ w573261 lw (G.v308409 (w892388 bs.2.2.2.1)).1
    (fun q => (w367226 bs.2.2.2.1 q).2) w574061 w760360 mt' ((w204830 γ).1 ta) i0 (w739145 w507880) (w807418 θ 1 i0).2.1 ⟨(w807418 θ 1 i0).1, w609610⟩
    (fun δ N' i => (w807418 δ N' i).2.2) d1 d2 (Nat.mul_pos w603763.frob.1 hR) d3 w485701
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ w591178 ≤ p ^ (c1 + w229224 + w234395 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + w421463 + w593578 + w858088 + w752463 + w670335 + w591178 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨w456038, w475049⟩ := w481399 p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk w573261 w265582
  refine ⟨_, _, x, w, _, θ, δ, w265582, ?_, fun w733844 => ?_, trivial⟩
  · rw [mul_comm w908345]
    exact ((mul_dvd_mul_right w603763.frob.2.2.1 w229224).trans (w472612 hR)).trans ((dvd_mul_right _ _).trans (w472612 hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := w456038 w733844
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩
end w581521.w380013
