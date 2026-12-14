import P.M18581
import P.M86607
import P.M42767
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309 w962158 w269440)
theorem w628144 (w929975 w946125 c₀ : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 w929975).v873474 ((w399838.Y.w943200 w946125).v873474 (w399838.Y.w943200 c₀))) (w399838.Y.v836415 1) w399838.Y.w943200 fun d => ∀ (X : ℝ) (r N B : ℕ), 2 ≤ X → ((B + 2 : ℕ) : ℝ) ≤ X → 0 < r → 0 < N → 0 < c₀ →
    Real.log r ≤ X ^ w929975 → N ≤ (B + 2) ^ w946125 → Le X (Real.log (r * N * c₀ : ℕ)) d :=
  ⟨_, fun X r N B hX hB w575353 n0 c0 hr hN => ((Le.add (i := w929975) ⟨hX, Real.log_natCast_nonneg r, hr⟩
    ((Le.w951349 (i := 1) ⟨hX, Nat.cast_nonneg _, by rwa [pow_one]⟩ w946125).o153732 hN)).add (Le.c hX c₀)).v376620 (Real.log_natCast_nonneg _) (by
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_self (N.cast_nonneg (α := ℝ)), Real.log_le_self (c₀.cast_nonneg (α := ℝ))])⟩
theorem w020844 (r₀ w946125 w548892 w383179 cS : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 r₀).v873474 ((w399838.Y.w943200 w946125).v873474 ((w399838.Y.w943200 w548892).v873474 ((w399838.Y.w943200 w383179).v873474 (w399838.Y.w943200 cS))))) (w399838.Y.v836415 1) w399838.Y.w943200 fun d => ∀ (Z : ℝ) (p B N m N' : ℕ), Le Z p 1 → Le Z (B + 2 : ℕ) 1 → N ≤ (B + 2) ^ w946125 →
    m ≤ p ^ w383179 → (N' : ℝ) ≤ (N * p + Real.log (((r₀ * N) ^ (r₀ * N * p) ^ w548892) ^ m : ℕ)) ^ cS → Le Z N' d :=
  ⟨_, fun Z p B N m N' hp hB hN hm h =>
    have n := (hB.w951349 w946125).o153732 hN
    have a := (Le.c hp.1 r₀).v558972 n
    (((n.mul hp).add (((((a.v558972 hp).w951349 w548892).v558972 ((hp.w951349 w383179).o153732 hm)).v558972 a).v376620 (Real.log_natCast_nonneg _)
      (by rw [← pow_mul]; exact w362747 _ _))).pow cS).v376620 N'.cast_nonneg h⟩
theorem w159152 (d₀ w946125 cN w593578 cH w234395 w752463 w930378 c w229224 w010438 : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 d₀).v873474 ((w399838.Y.w943200 w946125).v873474 ((w399838.Y.w943200 cN).v873474 ((w399838.Y.w943200 w593578).v873474 ((w399838.Y.w943200 cH).v873474 ((w399838.Y.w943200 w234395).v873474 ((w399838.Y.w943200 w752463).v873474 ((w399838.Y.w943200 w930378).v873474 ((w399838.Y.w943200 c).v873474 ((w399838.Y.w943200 w229224).v873474 (w399838.Y.w943200 w010438))))))))))) (w399838.Y.v836415 1) w399838.Y.w943200 fun d => ∀ (Z : ℝ) (p B N N' b f : ℕ), 1 < p → Le Z p 1 → Le Z (B + 2 : ℕ) 1 →
    N ≤ (B + 2) ^ w946125 → Le Z N' d₀ → p ^ b ≤ (N' * p) ^ cN → f ≤ p ^ w593578 → ∀ n, n = w593578 * (b + 1) → ∀ N₀,
    N₀ = p ^ (2 * n) * N' * p ^ (2 * n) → Le Z ((w234395 * w593578 * ((2 * n * p + 2) ^ cH + 1) * p ^ (n + 1)) ^ w752463 + N₀ +
      (N₀ + 2) ^ w930378 * p ^ c + ((N₀ + 2) ^ w930378 + (c + 1) * (f * w229224)) + (N * p) ^ w010438 : ℕ) d :=
  ⟨_, fun Z p B N N' b f h1 hp hB hN h' hb hf n e N₀ e' =>
    have k := Le.c hp.1
    have w153357 : Le Z (p ^ n : ℕ) _ := (((((h'.v558972 hp).w951349 cN).o153732 hb).v558972 hp).w951349 w593578).o153732 (by rw [e, ← pow_succ, ← pow_mul, mul_comm])
    have p2 : Le Z (p ^ (2 * n) : ℕ) _ := (w153357.w951349 2).o153732 (by rw [← pow_mul, mul_comm])
    have n0 : Le Z N₀ _ := ((p2.v558972 h').v558972 p2).o153732 e'.le
    have d := (n0.w173738 (k 2)).w951349 w930378
    ((((((((k w234395).v558972 (k w593578)).v558972 ((((((k 2).v558972 (w153357.o153732 (Nat.lt_pow_self h1).le)).v558972 hp).w173738 (k 2)).w951349 cH).w173738 (k 1))).v558972
      ((w153357.v558972 hp).o153732 (pow_succ p n).le)).w951349 w752463).w173738 n0).w173738 (d.v558972 (hp.w951349 c))).w173738
      (d.w173738 ((k (c + 1)).v558972 (((hp.w951349 w593578).o153732 hf).v558972 (k w229224))))).w173738 ((((hB.w951349 w946125).o153732 hN).v558972 hp).w951349 w010438)⟩
theorem w359815 : w789250 := by
  rintro S ⟨env, rec, root, w045498, grp, red, w857745, base, rat, w750611, w179563, tor, pass, w573453, theta, -, den, ord, -, w401430⟩ w754048 hb w420184 w344057 small
    w305471 w788948 w733844 D w996693 w051283 r₀ hr h2
  obtain ⟨g, c1, ζ, w617143, env⟩ := env D w996693
  obtain ⟨w229224, ζ', hR, w020316, rec⟩ := rec D w996693
  obtain ⟨w908345, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, w209388, w574720⟩ := w420086 w617143 w020316
  obtain ⟨w234395, hY, w045498⟩ := w045498 D _ g w996693
  obtain ⟨c2, -, grp⟩ := grp D _ g w996693
  obtain ⟨w915672, h3, w857745⟩ := w857745 D _ g w996693
  obtain ⟨w905775, -, base⟩ := base D _ g w996693
  obtain ⟨w383179, -, rat⟩ := rat D _ g w996693
  obtain ⟨w550517, -, w750611⟩ := w750611 D _ g w996693
  obtain ⟨w548892, -, w179563⟩ := w179563 D _ g w996693
  obtain ⟨w421463, -, tor⟩ := tor g.tow681938
  obtain ⟨w593578, hP, pass⟩ := pass D _ g w996693
  obtain ⟨w858088, -, w573453⟩ := w573453 D _ g w996693
  obtain ⟨w752463, -, ord⟩ := ord D _ g w996693
  obtain ⟨w564439, -, red⟩ := red D _ g w996693
  obtain ⟨w670335, -, w420184⟩ := w420184 D _ g w996693
  obtain ⟨w903376, -, w344057⟩ := w344057 D _ g w996693
  obtain ⟨cS, -, small⟩ := small w733844 D _ g w996693
  obtain ⟨cN, -, w305471⟩ := w305471 D _ g w996693
  obtain ⟨w010438, -, w788948⟩ := w788948 D _ g w996693
  obtain ⟨w929975, w754048⟩ := w754048 D w996693 w051283 g z w209388
  obtain ⟨cH, hb⟩ := hb D w996693 w051283
  obtain ⟨w946125, theta⟩ := theta D
  obtain ⟨w930378, den⟩ := den D
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = c1 + w229224 + w234395 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + w421463 + w593578 + w858088 + w752463 + w564439 + w670335 + w903376 + cS + cN + w010438 +
    cH + r₀ := ⟨_, rfl⟩
  have := w399838.Y.w588642.w309973 hc0.le
  obtain ⟨d1, w747348⟩ := w628144 w929975 w946125 c0.factorial
  obtain ⟨d2, w583709⟩ := w020844 r₀ w946125 w548892 w383179 cS
  obtain ⟨d3, w462446⟩ := w159152 d2 w946125 cN w593578 cH w234395 w752463 w930378 (w908345 * (w593578 * w229224)) w229224 w010438
  refine ⟨w908345 * (w593578 * w229224), d1 + w929975 + d3, by positivity, fun y k hη U t B w942729 w919495 ho gen w116464 hB => ?_⟩
  intro X
  have hX : ((B + 2 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [ho.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast Nat.le_add_left 2 B) hX
  have w595534 := w618419 gen.1.2.2 fun a h => w445624 (gen.2.2.1 a h)
  obtain ⟨θ, N, hN, w456816⟩ := theta y gen.1.1 t B hB w595534
  obtain ⟨r, k₁, w086941, w575353, w973183, w797567, fr, w726233, w754048⟩ := w754048 y k hη U t B w919495 ho gen w116464 hB
  refine ⟨r * N * c0.factorial, k₁, w086941, Nat.mul_pos (Nat.mul_pos w575353 w456816.1.1) c0.factorial_pos,
    (w747348 X r N B hX2 hX w575353 w456816.1.1 c0.factorial_pos w797567 hN).up (by omega), fr.trans (Nat.mul_le_mul_right _ (by omega)),
    fun q a b => ((w726233 q a b).mul_right _).mul_right _, fun p v u cp nd w331580 mk cg w510753 => ?_⟩
  haveI := Fact.mk v.hp.1
  have hc : c0 < p := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left _)
  have w127501 : N.Coprime p := (v.hp.1.coprime_iff_not_dvd.2 fun h => nd ((h.mul_left _).mul_right _)).symm
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (w574720 _ (w331580 z w973183)).1
  replace grp := grp p e eg (by omega)
  replace w857745 := (w857745 p e eg (by omega)).2
  replace w573453 := w573453 p e eg (by omega)
  replace red := red p e eg (by omega)
  replace w344057 := fun γ => w344057 p e eg (by omega) r₀ U t y u γ θ N
  have G : w452882 e := fun a h => ⟨(w857745 a (grp.2.1 h)).1, ((grp.1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : w007812 e (3 * r₀) w229224 w908345 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (w574720 _ (w331580 z w973183)).2, root p⟩
  obtain ⟨Y, w045498⟩ := w045498 p e eg (by omega)
  replace pass := pass p e eg (by omega) _ Y w045498
  obtain ⟨good, w754048⟩ := w754048 p e eg (fun h => nd ((h.mul_right _).mul_right _)) w331580
  obtain ⟨E₀, b₀, γ, w573261, bs₀⟩ := base p e eg (by omega) y u good mk
  obtain ⟨E, b, Λ, bs, ap⟩ := w754048 _ b₀ γ rfl bs₀
  have hγ := w892388 (e := e) bs.2.2.2.1
  obtain ⟨-, rat, w617307⟩ := rat p e eg (by omega) _ b γ bs
  have w833695 := w750611 p e eg (by omega) _ b γ bs
  have cm : ∀ {η j η' j'}, v568754 _ η j → v568754 _ η' j' → η * η' = η' * η → j * j' = j' * j := fun a a' h =>
    ((rat _ _ ((rat _ _ a).1 _ _ a').1).1 _ _ ((rat _ _ a').1 _ _ a).1).2.1 h
  have w454134 := w876351 w456816.2.1 (G γ hγ).1 (w040802 e.v.hp.1 (by omega) w573261 (w401430 D _ _ y u mk t w595534))
  have θy : w933418.v159054 θ y = y := w578470 gen.1.2.2 fun a h => pow_one θ ▸ ((w456816.2.2 1 one_pos).2 a).2 (gen.2.2.1 a h)
  have w889947 : w342685 p θ ∈ w234091 D p := ⟨N, θ, 1, w456816.1, (Matrix.mul_one _).symm, fun M _ _ => ⟨1, one_mem _, w206640.2 fun q => by
    rw [show w430843 (1 : w473129 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, w410623]; exact w238908 (norm_nonneg _)⟩⟩
  have r1 : v035323 (⟨y, 1, E⟩ : w300491 e) ⟨y, 1, E⟩ := by
    obtain ⟨_, -, -, -, -, _, _, a, -⟩ := bs.2.1
    exact (red.1 _ a.2.1).1
  have w592729 : ∀ i : ℕ, v035323 (⟨y, 1, E⟩ : w300491 e) ⟨y, 1 * w342685 p θ ^ i, E⟩ := fun i => by
    obtain ⟨-, -, β, -, e1, -⟩ := id w456816.1
    induction i with
    | zero => rwa [pow_zero, Matrix.mul_one]
    | succ i ih => exact (((red.2.1 _ _).2 ih).2.1 ⟨y, _, E * w933418.v083616 β⟩ (.inr ⟨N, w127501, θ, w456816.1, θy.symm, by simp [pow_succ'],
        by rw [Matrix.mul_assoc, ← w728465, e1, w501138, Matrix.mul_one]⟩)).v761929 E
  obtain ⟨w055364, w093797⟩ := w617307 _ (w857745 _ w889947).2 (w592729 w915672)
  obtain ⟨-, -, -, w885046, w262168, -, w398015⟩ := (rat _ _ w093797).2 (Commute.pow_left w454134.symm w915672)
  rw [← pow_mul] at w398015
  obtain ⟨η, w305028, w449444, w550086, w173977, w426855, w871836, i, w226981⟩ := (w179563 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk w573261 w942729
    cg).2 t θ N w127501 w456816 w595534 w510753
  obtain ⟨j, sj⟩ := w617307 η w305028 w449444
  obtain ⟨-, -, -, m, hm, hm', pp⟩ := (rat η j sj).2 w550086
  have ηθ : η ^ m * w342685 p θ ^ (w915672 * w885046) = _ * _ := Commute.pow_pow (w876351 w456816.2.1 (G η w305028).1 w426855) _ _
  have u0 := (rat _ _ pp.1).2 pp.2.1
  have w034736 := (rat _ _ w398015.1).2 w398015.2.1
  classical
  obtain ⟨ϱ, t1, t2, w823203⟩ := tor p e.toLoc (congrArg w837581.tow681938 eg) (by omega) b {j ^ m, w055364 ^ w885046} (w371469 bs.2.2.2.2.2).1 w833695.1
    bs.2.2.1 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨u0.1, w833695.2 _ _ pp, u0.2.1, u0.2.2.1, ⟨trivial, cm pp.1 w398015.1 ηθ⟩, pp.2.2⟩,
        w034736.1, w833695.2 _ _ w398015, w034736.2.1, w034736.2.2.1, ⟨cm w398015.1 pp.1 ηθ.symm, trivial⟩, w398015.2.2⟩)
  have w748634 := w823203 _ (Finset.mem_insert_self _ _)
  have w874698 := w823203 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨B₀, hB₀⟩ := w922166 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, w603763⟩ := pass ⊤ _ b γ ϱ B₀ bs (w371469 bs.2.2.2.2.2).2 t1 t2 hB₀
  obtain ⟨c, x, h, a1, a2⟩ := w603763.unit
  have w476996 := (G.v308409 (w892388 w603763.on.1)).1
  obtain ⟨𝔱, δ₀, d₀, mt, i0, c₀, w450000, e0, -, w085608, -, ta, w679790⟩ := w573453 Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (w603763.fix _ _ pp w748634) (w173977.pow hm)
  obtain ⟨δ', i', -, e'⟩ := w603763.w679082 R (by omega) mt
  obtain ⟨θ', w425588⟩ := w445484 (w603763.fix _ _ w398015 w874698) w476996 (ta _ w398015.1.1 ηθ.symm)
  obtain ⟨tg, -, w753228⟩ := w344057 γ Z.a 𝔱 Z.y δ' _ hr.out h2 (by omega) gen mk w573261 cg w510753 w456816 w603763.on.1 mt (ta γ hγ pp.2.1.symm)
    (Nat.mul_pos w603763.frob.1 hR) i' e' ⟨_, θ', Nat.mul_pos h3 w262168, w425588⟩
  have n0 := (w871836.pow m).1
  obtain ⟨η₁, j₁, q, N', p1, a₁, n1, s1, g1, sp⟩ := small p e eg (by omega) _ b γ θ N Z.a 𝔱 δ₀ _ (i * m) bs w127501 w456816.1 θy w454134.symm tg i0
    w085608 n0 (w110703 w476996 (w367226 w603763.on.1) c₀ (w739145 w450000) e0 (w871836.pow m)) (by
      obtain ⟨l, hl⟩ : ((r₀ * N) ^ i) ^ m ∣ (((r₀ * N) ^ (r₀ * N * p) ^ w548892) ^ m) ^ (i * m) := by
        rw [← pow_mul]
        exact pow_dvd_pow_of_dvd ((dvd_pow_self _ (pow_pos (Nat.mul_pos (Nat.mul_pos hr.out.pos w456816.1.1) e.v.hp.1.pos) _).ne').trans
          (dvd_pow_self _ hm.ne')) _
      have := w962158.mul (w894199 w476996 (w367226 w603763.on.1) c₀ (w739145 w450000) e0 (w226981.pow m)) (k := l)
        (Nat.pos_of_mul_pos_left (hl ▸ pow_pos n0 _))
      rwa [mul_comm, ← hl] at this)
  have u1 := (rat _ _ p1.1).2 p1.2.1
  have w673434 := (w679790 ϱ t1 w748634).2 j₁ p1.1.2.1 u1.2.1 (cm p1.1 pp.1 ((tg.2.2 _ p1.1.1).2 _ pp.1.1 a₁ (ta _ pp.1.1 rfl)))
  obtain ⟨w141602, δ₁, d₁, m1, w674330, c₁, w456038, e1, e2, -, -, -, w643365⟩ := w573453 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (w603763.fix _ _ p1 w673434) g1
  obtain ⟨wn, w457498, w105799, t8⟩ := w420184 p e eg (by omega) U t Λ _ b γ η₁ j₁ ϱ gen ap bs p1 (w753228 _ p1.1.1 a₁).1 (w753228 _ p1.1.1 a₁).2 t1 t2 w673434
    (w643365 ϱ t1 w673434).1
  obtain ⟨w940323, B₁, t9, t10, hB₁, hB₂⟩ := w305471 p e eg (by omega) Λ w457498 j₁ u1.1 Z.E δ₁ Z.y N' w105799 (t8 _ w673434)
    (w643365 w457498 (w793882 w105799) (t8 _ w673434)).1 (by
      rw [Matrix.rank, LinearMap.range_eq_top.2 (a1.v403300 a2.1), finrank_top, Module.finrank_fin_fun]) e2 m1.1.1
    (w356084 w456038 (w894199 w476996 (w367226 w603763.on.1) c₁ (w739145 w456038) e1 n1)) (w578470 m1.1.2.2 w674330.2.2)
  have w507880 : w342685 p θ ^ (w915672 * w885046) * η₁ = _ * _ := Commute.pow_left ((tg.2.2 _ p1.1.1).1.2 a₁).2.symm _
  clear w643365 e2 e1 w456038 c₁ w674330 m1 w753228 tg w425588 e' i' w679790 ta w085608 e0 w450000 c₀ i0 mt w476996 a1 a2 a₁ w603763
  obtain ⟨f, h₁, Q, Z, Δ, w603763⟩ := pass Λ _ b γ w940323 B₁ bs (w371469 wn).2 t9 (t10 _ (t8 _ t2)) hB₂
  obtain ⟨c, x, h, a1, a2⟩ := w603763.unit
  have w476996 := (G.v308409 (w892388 w603763.on.1)).1
  obtain ⟨𝔱, δ₂, d₂, mt, w399631, c₂, w475049, e0, -, -, rk, ta, -⟩ := w573453 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (w603763.fix _ _ p1 (t10 _ (t8 _ w673434))) g1
  obtain ⟨θ', w583220, w693887⟩ := w445484 (w603763.fix _ _ w398015 (t10 _ (t8 _ w874698))) w476996 (ta _ w398015.1.1 w507880)
  obtain ⟨x, hx, w, w', E', kw, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y U t Λ _ b γ w940323 _ f h₁ Q Z Δ _ hY hP w045498 gen ap bs wn w603763
    (hb p e.v _ (by omega))
  obtain ⟨α, β, a, b', w694113, w033666, dα, w986238, w574061, w760360, mt', w204830, δ, g2, w731638, w969539, w120277⟩ := w603763.w698839 R G (by omega) hR bs.2.2.2.1 mt
    (ta γ hγ p1.2.1.symm) mv (w593578 * w229224)
  have tr : ∀ {z η}, w342685 p z * Z.a = Z.a * η → w342685 p (β * z * α) * w'⁻¹ = w'⁻¹ * η := fun h => by
    rw [w439922, w439922, Matrix.mul_assoc, ← w986238, Matrix.mul_assoc, h, w986238, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w439922, w694113,
      w410623, Matrix.one_mul]
  have w727708 : w'⁻¹⁻¹ = w' := inv_eq_right_inv w574061
  have tγ := (w204830 γ).1 (ta γ hγ p1.2.1.symm)
  have i0 := w399631.map a b' w694113 w033666
  have n0 := w962158.w326740 (w962158.w326740 (w962158.v308409 dα w694113) (w894199 w476996 (w367226 w603763.on.1) c₂ (w739145 w475049) e0 n1)) dα
  have w609610 : D.n ≤ (minpoly ℚ (β * δ₂ * α)).natDegree - 1 + Module.finrank ℚ (𝔱.map β.mulVecLin) := by
    have h4 := w123808 w574061 (tr e0) q
    have h5 := Submodule.finrank_map_le α.mulVecLin (𝔱.map β.mulVecLin)
    rw [← Submodule.map_comp, ← mulVecLin_mul, w033666, mulVecLin_one, Submodule.map_id] at h5
    exact rk.trans (Nat.add_le_add (sp.trans (Nat.sub_le_sub_right h4 1)) h5)
  have w807418 := fun δ N' i => den _ x _ δ _ N' mt' i0 i n0 w609610
  have hF := Nat.mul_pos w603763.frob.1 hR
  obtain ⟨tg, w410407, -⟩ := w344057 γ w'⁻¹ _ x (δ ^ (f * w229224)) (w908345 * (w593578 * w229224) * (f * w229224)) hr.out h2 (by omega) gen mk w573261 cg w510753 w456816
    ((grp.1 _ (.inr ⟨3, rfl⟩)).2 _ kw).2.1 mt' (fun z h => by rw [w727708, ← mulVec_mulVec, tγ z h, mulVec_mulVec, w574061, one_mulVec])
    (by positivity) (g2.pow _) (by
      rw [← Matrix.one_mul (w342685 p _), ← w574061, Matrix.mul_assoc _ w', w969539, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 w574061,
        Matrix.mul_one]) ⟨_, _, Nat.mul_pos h3 w262168, w583220.map a b' w694113 w033666, tr w693887⟩
  rw [w727708] at w410407
  obtain ⟨⟨s1', w407511⟩, s2⟩ := w788948 p e eg (by omega) _ b γ u t θ N w w' _ U x bs mk w573261 w127501 w456816 w595534 lw tg hx w410407 fun M l => (st M l).1.2
  have w512847 : 2 ≤ X + p := le_add_of_le_of_nonneg hX2 p.cast_nonneg
  have lp : Le (X + p) p 1 := ⟨w512847, p.cast_nonneg, by rw [pow_one]; linarith⟩
  have w635617 : Le (X + p) (B + 2 : ℕ) 1 := ⟨w512847, Nat.cast_nonneg _, by rw [pow_one]; exact le_add_of_le_of_nonneg hX p.cast_nonneg⟩
  refine ⟨_, _, x, w, _, _, δ, w414273
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ w573261 lw (G.v308409 hγ).1 (fun q => (w367226 bs.2.2.2.1 q).2) w574061 w760360 mt' tγ i0 n0
    (w807418 _ 1 i0).2.1 ⟨(w807418 _ 1 i0).1, w609610⟩ (fun δ N' i => (w807418 δ N' i).2.2) g2 w731638 hF w969539 w120277
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ ?_⟩) ?_ ?_ ?_, ?_,
    (w462446 _ p B N N' B₁ f e.v.hp.1.one_lt lp w635617 hN (w583709 _ p B N m N' lp w635617 hN hm' s1) hB₁ w603763.frob.2.1 _ rfl _ rfl).up (by omega),
    ⟨s1', fun N g a b c d f => (w407511 N g a b c d f).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩, s2⟩
  iterate 4 omega
  rw [mul_comm w908345]
  exact ((mul_dvd_mul_right w603763.frob.2.2.1 w229224).trans (w472612 hR)).trans ((dvd_mul_right _ _).trans (w472612 hT))
end w581521.w380013
