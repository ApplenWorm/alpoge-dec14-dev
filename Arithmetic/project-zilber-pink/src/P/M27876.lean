import P.M39537
import P.M80438
import P.M77392
import P.M24734
import P.M11057

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.M.w072959
open w581521 w581521.w397618 w581521.w397618.w534253 w399838.K Matrix
variable {R R' N : ℕ} {κ ι α β : Type} [Fintype κ] [Fintype ι] [v405338 ℂ α] [v405338 ℂ β]
theorem w504751 {a : α} {b : β} (h : w816339 ℂ R a b) (l : R ≤ R') : w816339 ℂ R' a b :=
  fun j => (h j).imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).up l⟩, p.2⟩
theorem w039537 {f g : α → ℂ} (h : w704041 ℂ R fun p : α × ℂ => p.2 * g p.1 - f p.1) (h' : w704041 ℂ R fun p : α × ℂ => p.2) (a : α) :
    w816339 ℂ R a (f a / g a) := by
  by_cases z : g a = 0
  · exact w272860 h' (div_eq_zero_iff.2 (.inr z)) ⟨1, one_ne_zero⟩
  · exact w272860 h (sub_eq_zero.2 (div_mul_cancel₀ _ z)) ⟨f a / g a + 1, show (_ + 1) * g a - f a ≠ 0 by
      rwa [add_mul, div_mul_cancel₀ _ z, one_mul, add_sub_cancel_left]⟩
theorem w011156 (b : w524132 R) (n : Fintype.card κ ≤ R) (l : N ≤ R) (x : κ → ℂ) (i j : κ) :
    w816339 ℂ (A 1 R) x (x i / x j) ∧ ∀ v : ℂ, w816339 ℂ (A 1 R) (x, v) (x i ^ N * v / x j ^ N) := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) N 0 := ⟨l⟩
  exact ⟨w039537 (f := fun x : κ → ℂ => x i) (g := fun x : κ → ℂ => x j) (P.mono (v132842 (w407511 b) 30) (w102175 b 30)) (P.mono (v132842 (w407511 b) 30) (w102175 b 30)) x,
    fun v => w039537 (f := fun p : (κ → ℂ) × ℂ => p.1 i ^ N * p.2) (g := fun p : (κ → ℂ) × ℂ => p.1 j ^ N) (P.mono (v132842 (w407511 b) 30) (w102175 b 30))
      (P.mono (v132842 (w407511 b) 30) (w102175 b 30)) (x, v)⟩
theorem w644741 (b : w524132 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card ι ≤ R) (l : N ≤ R) (ε : κ → Fin N → ι)
    {S : (ι → ℂ) × (ι → ℂ) → Prop} (h : w671894 R S) :
    w671894 (A 1 R) fun w : κ → ℂ => ∃ u : ι → ℂ, ∃ t : ℂ, S (u, u) ∧ t ≠ 0 ∧ ∀ i, w i = t * ∏ j, u (ε i j) := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : w219439 (w407511 b) N 0 := ⟨l⟩
  have := (w673381.v376620 (s := w407511 b) h).comp
  exact w078961 b
theorem v563462 {F : ℕ → ℕ} (g : w265480 F) (no : w273120 F) (de : w951829 F) (un : w017648 F) (w022064 : w758404 F) {T : w534253} (m : T.w558391) (h : v132643 m R) :
    ∃ c : w340002, c ≠ 0 ∧ ∀ I, w467740 m (F^[5] R) (c • m.J I) := by
  classical
  obtain ⟨ξ, hξ⟩ := (no T m R h).2.1
  have c := g.v157470 h.1
  obtain ⟨b, h1, -, h2, h3, -⟩ := id h
  have n' := w693945.ad (j := 0) b h2 (w693945.w220534 (a := 1) b (by decide))
  have n := (w693945.ad b (w693945.v665522 b (w693945.v381367 h3) n') (w693945.w220534 (a := 1) b (by decide))).trans g.w636913
  replace n' := (w693945.w857491 b (w693945.v381367 h1) n').trans g.w636913
  choose t ht using fun (I : Fin (T.n + 1) → m.κ) (a : Fin T.n) => (T.w101846 _).2 ⟨1, _, _, m.w617143 (I a.succ), m.w617143 (I 0), rfl⟩
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f := ⟨_, IsFractionRing.lift_algebraMap (g := (T.ev ξ).toRingHom) hξ⟩
  have q := w011156 (N := T.k * (T.n + 1)) (le_trans b c.2.1 : w524132 (F R)) (h1.trans c.2.1) (by omega) (w594299 m ξ)
  have a := g.w636913 (R := F R) (j := 1)
  have r : ∀ I a, w816339 ℂ (F (F R)) (w594299 m ξ) (e (T.φ (t I a))) := fun I _ => by
    rw [ht, map_div₀, he, he]; exact w504751 (q _ _).1 a
  refine un T m (F (F (F (F R)))) h.up _ m.J ξ _ (by omega) (by rw [Fintype.card_fun, Fintype.card_fin]; omega) hξ
    (fun I => ⟨m.w353905 I, v169275.P.w689833 I, fun I' => ?_⟩) fun x => (m.w729444 x).imp fun I k =>
      right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne k.1)
  rw [← he, ← he, m.jac I _ (ht I), m.jac I' _ (ht I'), map_mul, map_mul, map_pow, map_pow, he, he, mul_div_mul_comm, div_mul_eq_mul_div,
    ← map_div₀]
  exact w022064 _ _ _ (show 65536 ≤ _ by omega) (((Fintype.card_prod _ _).trans (mul_one _)).trans_le (by omega)) (show 1 ≤ _ by omega) _ _ _
    (de T m _ h.up ξ e (t I') (t I) hξ he (by rintro ⟨a, u | u⟩; exacts [r I' a u, r I a u]))
    (w504751 ((q _ _).2 _) (by omega))
theorem w659297 {D : w063846} {M k r : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} (h : w240050.w053045 M k θ) : v568754.w654877 D M θ k := by
  obtain ⟨⟨𝒯, b, -⟩, w450000, f, -, u⟩ := h
  obtain ⟨k', w⟩ := b.full
  refine ⟨w450000, fun j g => ⟨u j g, fun ⟨P, p, e⟩ => ⟨((w.2 j g).2 ⟨P, p, e⟩).1, fun γ m y x => ?_⟩⟩⟩
  rw [e _ (v286093.w688049 (v783488.w851393.w206181 m) x), e y x, pow_mul, mul_comm]
  exact (congrArg (MvPolynomial.aeval · P) (funext fun i => ((f i).2 γ m y x).trans (mul_comm _ _))).trans (w934757.w176056 p _ _)
theorem w066042 (D : w063846) : w271790 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.v804134 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [w343542, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
end w399838.M.w072959
namespace w581521.v132643.G
open Matrix Complex MvPolynomial w581521.w964983 w581521.w964983.P w581521.w397618
open w581521.v783488 (w122178)
open w933418 (w940399 v159054 v083616 w277309)
open w399838 (w224615 w451509 w733626)
open w399838.M (w231743 w467740 w594299 w355405)
open W (w439279)
variable {D D' : w063846} {c : w122178 D} {Y : w947202} {w344810 : w120082} {T : w534253} (K : (w996675 c Y w344810).w528174 T) {F : ℕ → ℕ}
theorem w056399 (g : w399838.w265480 F) (sc : ∀ R (m : T.w558391), w399838.M.v132643 m R → ∃ c : w397618.w340002, c ≠ 0 ∧ ∀ I, w467740 m (F^[5] R) (c • m.J I))
    (w475049 : W.w390492 K.pt K.g) (J₁ n) {α β j} (h : w813652 D D' α β) (J : w861890 α j) (C : D'.v410370) {M w e R : ℕ} (s1 : w224615 D R) (s2 : w224615 D' R)
    (lv : w399838.v080436 M R) (nm : w399838.w536022 C M (F R)) (w685942 : w399838.w671894 (F R) (w399838.w547025 D'.X (C.θ M) fun y => C.θ M (w343542 (1 : w427199 D'.n ℚ) *ᵥ y + 0)))
    (wt : v568754.w654877 D' M (C.θ M) w) (k : T.k = w * (e + 1)) (kl : T.k ≤ F (F R)) : ∃ m, w231743 (w733626 F R) (w215611 K J₁ n) α C M m ∧
      ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s s' : ℂ), ∀ y ∈ D.X, ∀ i,
        T.ev ((w215611 K J₁ n).sec y) (m.z i) = (∏ l, C.θ M (v159054 α y) (ε i l) * (s * (j y)⁻¹ ^ w)) * s' := by
  obtain ⟨p, d, lm⟩ := lv
  obtain ⟨s, θ, s0, hθ, b⟩ := w763651 c Y w344810 h J C p d wt
  have w702372 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have w066881 := fun m ε s' (f : w439279 K.pt K.g (h.v080436 M) θ (C.𝒯 M) (e := e) m ε s') (y : D.X) i =>
    (f.ev.2 y i).trans (congrArg (· * s') (Finset.prod_congr rfl fun l _ => hθ y (ε i l)))
  have v : ∀ m ε s', w439279 K.pt K.g (h.v080436 M) θ (C.𝒯 M) (e := e) m ε s' → ∀ (t : ℂˣ) (y : D.X) i, T.ev (K.pt (t, y)) (m.z i) =
      t * ((s * (j y)⁻¹ ^ w) ^ (e + 1) * s') * ∏ l, C.θ M (v159054 α y) (ε i l) := fun m ε s' f t y i =>
    (congrArg (T.ev · _) ((K.sc t 1 y).trans (by rw [mul_one])).symm).trans ((m.w617143 i _ _).trans ((congrArg _ (w066881 m ε s' f y i)).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring)))
  have ch := g.v157470 s1.1
  have r1 := nm.r
  have e1 : e + 1 ≤ T.k := k ▸ Nat.le_mul_of_pos_left _ wt.1
  have r2 : C.r M ^ (e + 1) ≤ F (F (F R)) := g.pow _
  have w080042 := (w399838.w693945.ad (j := 0) (le_trans s1.1 ch.2.1) r1 (w399838.w693945.w220534 (a := 1) (le_trans s1.1 ch.2.1) (by decide))).trans g.w636913
  have w773159 : T.n ≤ R := (K.can.2.trans n).trans_le (le_trans (show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
    (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))) s1.2.1.1)
  have m0 : ∀ m ε s', w439279 K.pt K.g (h.v080436 M) θ (C.𝒯 M) (e := e) m ε s' → w399838.M.v132643 m (F (F (F (F R)))) := fun m ε s' f => by
    have n1 : Fintype.card m.κ = C.r M ^ (e + 1) := (Fintype.card_congr ε).trans (by simp)
    have w570428 := f.deg
    have z := fun y => mul_ne_zero (pow_ne_zero (e + 1) (w702372 y)) f.ev.1
    rw [Fintype.card_fin] at w570428
    refine ⟨show 65536 ≤ _ by omega, by omega, by omega, by omega, by omega, (congrArg (w399838.w671894 _) (funext fun x => propext ⟨?_, ?_⟩)).mp
      (w399838.K.P.w377051 (w399838.M.w072959.w644741 (R := F (F (F R))) (show 65536 ≤ _ by omega) (by omega) ((Fintype.card_fin _).trans_le (by omega))
        (by omega) ε (w399838.K.P.w377051 w685942 (by omega))) g.w636913)⟩
    · rintro ⟨u, t, ⟨y, o, r, _, w575353, -, q⟩, t0, a⟩
      obtain ⟨y, rfl⟩ := w020667 h o
      obtain rfl : u = _ := congrArg Prod.fst q
      refine ⟨K.pt (.mk0 _ (div_ne_zero (mul_ne_zero t0 (pow_ne_zero (e + 1) w575353)) (z y)), y), funext fun i => (v m ε s' f _ y i).trans ?_⟩
      simp only [a, Units.val_mk0, div_mul_cancel₀ _ (z y), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      exact mul_assoc _ _ _
    rintro ⟨x, rfl⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
    exact ⟨_, _, ⟨_, h.1.2 _ y.2, 1, 1, one_ne_zero, one_ne_zero, by simp only [L.w261683, one_mulVec, add_zero, one_smul]; rfl⟩,
      mul_ne_zero t.ne_zero (z y), v m ε s' f t y⟩
  obtain ⟨m, ε, s', f, w894543, E, e2, w743280⟩ := w475049 _ _ _ _ _ e _ b k fun m ε f => sc _ m (m0 m ε _ f)
  have w023526 : F^[5] (F (F (F (F R)))) ≤ w733626 F R := g.w382937 9
  have key : ∀ σ y y' u, σ (C.ζ M) = C.ζ M → (∀ c ∈ E, σ c.1 = c.1) → C.w180751 σ y y' u → w217210 M (u M) 1 → ∃ Φ, T.w926396 σ Φ ∧
      (∀ i, Φ (m.z i) = m.z i) ∧ ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.w499190 N, α * (w215611 K J₁ n).mat g = w277309 γ.1 * α → g ∈ A) →
        ∀ x x' v, C.w180751 σ (v159054 α ((w215611 K J₁ n).pr x)) (v159054 α ((w215611 K J₁ n).pr x')) v → w217210 (M * N) (v (M * N)) (u (M * N)) →
          ∃ s : ℂˣ, T.w737117 σ Φ A x (s • x') := fun σ y y' u a a' q r => by
    obtain ⟨Φ, f1, f2, w207706⟩ := w743280 σ _ _ a' (w083164 c Y w344810 h J C p d q)
      (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
        rw [mul_one] at t'
        have := w708655 ((C.ex M σ p d a).2 _ _ v t (w234091.w917721 t' r)).2.2 ((map_ne_zero σ).2 (w702372 y)) (w702372 y')
        simp only [← map_mul, ← hθ] at this
        exact this
    refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
    have := w207706 N A t (fun γ m => (h.v509008.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
      (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
    rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this
  obtain ⟨ζ, w617143, w020316⟩ := w624951.P.v418731 ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  exact ⟨m, ⟨⟨w399838.M.w899648 s1, w399838.M.w899648 s2, ⟨p, d, by omega⟩, ⟨(m0 m ε _ f).up, fun I => (w894543 I).up w023526⟩, h.v475459⟩,
    ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (f.w499190 _)).trans h.v509008, ⟨e, ε, fun x =>
      ⟨_, fun i => (congrArg (T.ev · _) (K.pt.apply_symm_apply x).symm).trans (v m ε s' f (K.pt.symm x).1 (K.pt.symm x).2 i)⟩,
      fun A _ => A.card_le_univ.trans ((Nat.le_succ _).trans f.deg.ge), f.w344779⟩, ζ, (w617143.tower_top (A := ℚ)).isAlgebraic,
      fun σ y y' u a => key σ y y' u (w624951.P.w057925 (w020316 _ (.inl rfl)) a) fun b t => w624951.P.w057925 (w020316 _ (.inr ⟨b, t, rfl⟩)) a⟩,
    fun σ y y' u a => key σ y y' u (a _ (w355405 nm.ζ)) fun b t => a _ (w355405 (w399838.K.P.w174985 (algebraMap w397618.w340002 ℂ) (e2 b t)) w023526)⟩,
    ε, s, s', fun y q i => (congrArg (fun z => T.ev (K.pt (1, z)) _) (w056166 q)).trans (w066881 m ε s' f ⟨y, q⟩ i)⟩
theorem w709531 (Y : w947202) (w344810 : w120082) (w589363 : w868753) {S : w911996} (g : w399838.w265480 F) (nm : w451509 F S) (no : w399838.M.w273120 F) (de : w399838.M.w951829 F)
    (un : w399838.M.w017648 F) (w022064 : w399838.M.w758404 F) : w399838.M.w930257 (w733626 F) S ∧ w399838.M.w415626 (w733626 F) S := by
  have sc := fun (T : w534253) R (m : T.w558391) => w399838.M.w072959.v563462 (R := R) g no de un w022064 m
  have w685942 := fun D M R (s : w224615 D R) (l : w399838.v080436 M R) => nm.w779923 D D 1 0 M M R s s l l (fun i j => by
    rw [one_apply]; split_ifs; exacts [Int.cast_one (R := ℚ) ▸ w399838.M.w436009 s.1 le_rfl, Int.cast_zero (R := ℚ) ▸ w399838.M.w436009 s.1 zero_le_one])
    (fun _ => show w399838.w123946 R (0 : ℝ) from Int.cast_zero (R := ℝ) ▸ w399838.M.w436009 s.1 zero_le_one) (w399838.M.w072959.w066042 D)
  have w210497 : ∀ {D D' : w063846} {α β}, w813652 D D' α β → ∃ j, w861890 α j ∧ (D = D' → α ≍ (1 : w427199 D.n ℚ) → j = 1) := fun h =>
    h.v475459.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := w589363 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : w063846, w861890 (D := D) (D' := D) 1 1 := fun D => (w210497 w020710).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : w063846} {α β j}, w813652 D D' α β → w861890 α j → ∀ (C : D'.v410370) {M w}, 0 < M → 3 ∣ M → v568754.w654877 D' M (C.θ M) w → ∀ e,
      ∃ (c : w122178 D) (T : w534253), c.N = w293545 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ ∃ K : (w996675 c Y w344810).w528174 T, W.w390492 K.pt K.g := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.w130284 D) (Y.w130284 D')
    obtain ⟨_, θ, -, -, m⟩ := w763651 c Y w344810 h J C p d wt
    obtain ⟨T, k⟩ := W.w351066 (w996675 c Y w344810) _ ⟨⟨_, w, _, e, θ, m.tow053045, rfl⟩, v111333 c Y w344810 h J C⟩
    have := (Y.w599009 D D' α ⊤ _ h.v939934 w964983.v715206.w831843).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.w457948 ⊤ D.y₀ = w293545 D.L D.y₀ by rw [w063846.w457948, show w398963 (⊤ : w508236 D.n) = ⊤ from top_unique fun _ _ => L.w889875, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ w350410)).1.trans this), k⟩
  refine ⟨fun D R l D' α M w702372 lR s h => ?_, fun D M R s l => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, w813652 D (D' i) (α i) β)
    choose j J _ using fun i => w210497 (v i)
    have N := fun i => nm.nm _ _ R (h i).2.1 (h i).2.2
    choose w wl wt using fun i => (N i).bs
    replace wt := fun i => w399838.M.w072959.w659297 (wt i)
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, K, w475049⟩ := key (v ⟨0, w702372⟩) (J _) _ (h _).2.2.1 (h _).2.2.2.1 (wt _) (e ⟨0, w702372⟩)
    have ch := g.v157470 s.1
    exact ⟨T, w215611 K (J₁ D) n, fun i => (w056399 K g (sc T) w475049 _ n (v i) (J i) _ s (h i).2.1 (h i).2.2 (N i) (w685942 _ _ _ (h i).2.1 (h i).2.2)
      (wt i) (k.trans ((he _).symm.trans (he i))) ((k.trans (he _).symm).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => wl i).trans
        (g.pow _ le_rfl ((Finset.card_fin l).trans_le (by omega)))))).imp fun _ => And.left⟩
  obtain ⟨w, wl, wt⟩ := (nm.nm D M R s l).bs
  replace wt := w399838.M.w072959.w659297 wt
  obtain ⟨c, T, n, k, K, w475049⟩ := key w020710 (J₁ D) _ l.1 l.2.1 wt 0
  obtain ⟨m, a, ε, t, t', b⟩ := w056399 K g (sc T) w475049 (J₁ D) n w020710 (J₁ D) _ s s l (nm.nm D M R s l) (w685942 D M R s l) wt k
    ((k.trans (mul_one w)).trans_le (wl.trans (g.m768693 _)))
  exact ⟨T, _, m, ⟨a, rfl⟩, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), t * t', fun y q i => (b y q i).trans
    ((congrArg (· * t') (by simp [w221738, mul_comm])).trans (mul_right_comm t _ t'))⟩
end w581521.v132643.G
