import P.M77021
import P.M49224
import P.M42248

set_option autoImplicit false
noncomputable section
namespace w228282.w334846
open Matrix Complex w810138 Filter Topology Metric MvPolynomial w228282.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w056784 (w334230 w804152 v080436 w863139 w638137 w033789)
open w056784.S (ad w613781 w517979)
open w299695 (E w524132 Le)
attribute [local irreducible] w299695.E w299695.w731930

theorem w416130 {M : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) (T : w300491 (g + r)) :
    (fun i => eval (co M T) (monomial (D.α i) (1 : ℂ))) = D.θ T := funext fun i => by rw [v974137.θ, w011656]
theorem w410458 (G : w486896) (l : w326116) (X : w228282.B.v479324) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝔲 : Sub r} (D : v974137 g r M 𝔲) {R δ : ℕ}
    (d1 : ∀ i, (D.α i).degree ≤ R) {V : Set (w300491 (g + r))} (hV : w299695.w981314 (w982834 g r) D.θ Set.univ R V) {γ : w467740 (g + r)}
    (hγ : w419489 γ) (Z : w380327 g r M 𝔲) (d2 : ∀ i, (Z.β' i).degree ≤ δ) (d3 : R * R ≤ δ) :
    ∃ (β : Type) (f : β → MvPolynomial (w247873 g r M) ℂ), (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧
      ∀ T ∈ w982834 g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ v089970 γ.1 '' V ∩ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, w570428⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k w456038 w475049 using fun P : 𝒢 => (h1 P.1 P.2).1
  have hh : ∀ P : 𝒢, (bind₁ (fun i => monomial (D.α i) (1 : ℂ)) P.1).IsHomogeneous (n * k P) := fun P => by
    rw [← aeval_eq_bind₁]
    exact (w475049 P).aeval _ fun i => isHomogeneous_monomial 1 (w570428 i)
  choose f f1 f2 using fun P : 𝒢 => X.w400668 hM hd (w208700 l hγ) (hh P)
  refine ⟨_, Sum.elim f fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, ?_, fun T hT => ?_⟩
  · rintro (P | i)
    exacts [⟨_, (Nat.mul_le_mul n1 (w456038 P)).trans d3, f1 P⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  have e := w303234 G l (w208700 l hγ) hT
  rw [inv_inv] at e
  have w207706 : ∀ P, eval (co M T) (f P) = 0 ↔ eval (D.θ (v089970 γ⁻¹.1 T)) P.1 = 0 := fun P => by
    rw [f2 P T hT, w979088, w416130]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, w228282.C.w678438, one_mul, sub_eq_zero, w207706]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨v089970 γ⁻¹.1 T, ⟨w893910 G l (w208700 l hγ) hT, fun P c => a ⟨P, c⟩⟩, e⟩, hT, funext b⟩
  · rintro ⟨⟨T', a, rfl⟩, b⟩
    refine ⟨fun P => ?_, congrFun b.2⟩
    rw [w303234 G l hγ a.1]
    exact a.2 P.1 P.2

theorem w444814 {R : ℕ} (hR : w524132 R) : (0 : ℝ) < 1 / E 1 R :=
  one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 1)))
theorem w244363 (G : w486896) (l : w326116) (w057762 : w810138.N.w679189) {R : ℕ} (hR : w524132 R) (h : g ≤ R) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    ∃ γ : w467740 (g + r), w419489 γ ∧ w334230 (v089970 γ.1 T) ∧ w869835 (1 / E 1 R) (v089970 γ.1 T) :=
  (w228282.w556393.w709523 G.f.w586532 l.w057649 l.w051665 l.w176739 w057762 hT).imp fun _ a => ⟨a.1, a.2, a.2.1, w506890 (w444814 hR)
    (one_div_le_one_div_of_le (by unfold w810138.N.v040221; positivity) (Nat.cast_le.2 (w517979 hR h))) ((w057762 g).2 _ a.2.2.1), a.2.2.2⟩
theorem w860225 {n : ℕ} (U : Set (v460876 n ℂ)) (T : w300491 n) : w439201 U T < 4 * (n * n) + 1 ∧ w928543 U T < 4 * (n * n) + 1 := by
  have w575353 : w439201 U T ≤ n * n := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : w928543 U T ≤ 4 * (n * n) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  omega
theorem v707039 {R N : ℕ} (h : 1 ≤ N) : N + R ≤ (1 + R) * N := by nlinarith
theorem w414030 (R m : ℕ) {N : ℕ} (h : 1 ≤ N) : ((1 + R) * N + 2) ^ m ≤ ((R + 3) * N) ^ (m + 1) :=
  (Nat.pow_le_pow_left (by nlinarith) m).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h) m.le_succ)
theorem w861273 (R N m : ℕ) {e : ℕ} (h : 0 < e) : ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) ≤
    (R + 3 : ℕ) * (N : ℝ) ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (m + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h))).trans_eq (Real.rpow_one _)) (by positivity)
theorem w246428 {R n M i x r e m c B ι : ℕ} (hR : w524132 R) (hn : n ≤ R + R) (hM : M ≤ R) (hi : i ≤ R) (hr : r ≤ R)
    (hx : x ≤ r * r + 1) (he : e ≤ R) (hm : m ≤ E 11 R) (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hB : B = 4 * (n * n) + 1)
    (hι : ι = (n + n) * (n + n) * ((n + n) * (n + n))) : c * i ^ x * (B * B) *
      w216463 ι (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R * (R + 3) ≤ E 30 R := by
  rw [w216463]
  have mu := @w056784.S.v665522
  have A : ∀ {k a}, a ≤ R → Le 0 (E k R) a := fun a => .v570375 (w299695.w718892 _ a)
  have n1 : ∀ {k}, Le 0 (E k R) 1 := .v952775
  have w074350 : ∀ {k}, Le 0 (E k R) 3 := .v952775
  have w809400 : ∀ {k}, Le 0 (E k R) 4 := .v952775
  have cn : ∀ {k}, Le 1 (E k R) n := (ad (A le_rfl) (A le_rfl)).v558824 hn
  have w010438 : ∀ {k}, Le 4 (E k R) B := ((ad (mu w809400 (mu cn cn)) n1).v558824 hB.le).mono (by norm_num)
  have ci : Le 4 (E 11 R) ι := ((mu (mu (ad cn cn) (ad cn cn)) (mu (ad cn cn) (ad cn cn))).v558824 hι.le).mono (by norm_num)
  have w067778 := ((w299695.w249048 (w299695.v791119 hR ((ad ci (Le.v952775 (j := 0) (a := 40))).mono (by norm_num))) _).trans
    (w299695.w566885 _ (w299695.v791119 hR ((ad (ad (ad (ad (ad (mu (A le_rfl) (A le_rfl)) (mu w809400 (A hM))) (mu (ad (ad w010438 w010438) n1) w074350))
      (mu (ad (Le.v570375 (j := 0) hm) n1) (A he))) ci) (Le.v570375 (j := 0) (w299695.w848451 (show 9 ≤ 11 by norm_num) R))).mono
        (by norm_num))))).trans (w299695.w781078 12 R).ge
  have w040329 : Le 2 (E 13 R) x := (ad (mu (A hr) (A hr)) n1).v558824 hx
  have cg : Le 6 (E 13 R) c := ((mu (A hi).v576702 (w613781 (mu w809400 (A hM)) (mu w040329 (A hi)))).v558824 hc).mono (by norm_num)
  exact (w299695.v791119 hR ((mu (mu (mu (mu cg (w613781 (A hi) w040329)) (mu w010438 w010438)) (Le.v570375 (j := 0) w067778)) (ad (A le_rfl) w074350)).mono
    (by norm_num))).trans (w299695.w848451 (by norm_num) R)

attribute [local irreducible] w216463

theorem w611661 (G : w486896) (l : w326116) (b : w920562) (w057762 : w810138.N.w679189) (w656176 : w638137) (cn : w804152) {κ₁ κ₂ κ₃ : ℕ} (al : w824166 κ₁)
    (ju : w714570 κ₂) (w636601 : w018208 κ₃) (ms : w357124) (hκ : κ₁ ≤ 7 ∧ κ₂ ≤ 7 ∧ κ₃ ≤ 7 := by norm_num) : w033789 :=
    fun g M lv r 𝔲 D R w785716 g₁ r₁ e V gg rr e0 w316332 cut s hs' n N S w966260 h1 h2 h3 => by
  classical
  have w568345 : v080436 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨w785716, -, f2, w669737⟩ := w785716
  have hg := (w656176 g M w568345).good
  obtain ⟨m1, w066881⟩ := (w656176 g M w568345).pure.1.1.le
  have hR : w524132 R := lv.w744622.mono (m1.trans w785716.1)
  have w011638 : g ≤ R := le_self_add.trans w785716.2
  have rR : r ≤ R := le_add_self.trans w785716.2
  have w678882 : R + R ≤ E 1 R := w299695.w938564 hR (Le.add (.v570375 le_rfl) (.v570375 le_rfl))
  have ha := al g M (lv.mono hκ.1 le_rfl)
  replace ju := ju g M (lv.mono hκ.2.1 le_rfl)
  replace w636601 := w636601 g M (lv.mono hκ.2.2 le_rfl)
  have hV : F.v556251 (w982834 g r) D.w357546 V := cut.v417229 subset_rfl
  have hd : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.w441847.2.1
  have X := v627290 G l b
  have w841755 := b.w860498 g r M _ _ hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨Γ, w752123, hΓ⟩ := X.w601882 (g := g) (r := r) lv.1 hd
  have s2 := (b.w404797 g r M _ _ hg 𝔲 D).2
  choose Z₀ w617143 w020316 using w228282.C.w335968 (g := g) (M := M) D.symm
  have w109143 := w216120 (g := g) G l D.symm w669737 g₁ r₁
  obtain ⟨m, w566685, ms⟩ : ∃ m ≤ E 11 R, w074837 (g₁ + g) (r₁ + r) (1 / E 1 R) m := by
    obtain ⟨m, a1, a2⟩ := ms (g₁ + g) (r₁ + r) _ (w444814 hR) (E 1 R) (hR.E 1) ((Nat.add_le_add (gg.trans w011638) w011638).trans w678882)
      ((Nat.add_le_add (rr.trans rR) rR).trans w678882) (by rw [one_div, inv_inv])
    refine ⟨m, a1.trans_eq (w299695.w579519 10 1 R), fun 𝔥 T N a b c => ?_⟩
    obtain ⟨H, _, d1, d2, -⟩ := a2 𝔥 T N a b c
    exact ⟨H, fun k i j => (d1 k i j).1, d2⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 4 * ((g₁ + g + (r₁ + r)) * (g₁ + g + (r₁ + r))) + 1 := ⟨_, rfl⟩
  have hB : ∀ U (T : w300491 (g₁ + g + (r₁ + r))), w439201 U T < B ∧ w928543 U T < B := eB ▸ w860225
  have w370917 : ∀ γ : Γ.filter w419489, w419489 γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z w209388 w512847 using fun (γ : Γ.filter w419489) (o : w570889 r → w529675 g M) => w080628 G l X lv.1 hd w841755 (Z₀ o) (w370917 γ)
  obtain ⟨γ₁, r1, -, r2⟩ := w244363 G l w057762 hR (gg.trans w011638) hs'
  obtain ⟨K, hK⟩ : ∃ K, K = w216463 (Fintype.card (w218667 (g₁ + g + (r₁ + r)))) (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R :=
    ⟨_, rfl⟩
  have nu : Fintype.card ((Γ.filter w419489 × (w570889 r → w529675 g M)) × Fin B × Fin B) * K * (R + 3) ≤ E 30 R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun (α := w570889 r), hK]
    exact w246428 hR (by have := w785716.2; omega) (m1.trans w785716.1) (by simpa [two_mul] using w066881.trans w785716.1) rR (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) w316332 w566685
      ((Finset.card_filter_le _ _).trans (w752123.trans_eq (by rw [Fintype.card_prod]))) eB
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin])
  replace h3 : (∑ _ : (Γ.filter w419489 × (w570889 r → w529675 g M)) × Fin B × Fin B, (K : ℝ)) *
      ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) < S.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (w861273 R N m e0) (Nat.cast_nonneg _)).trans ?_) h3
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 nu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  clear nu eB w752123
  obtain ⟨x, S', t1, t2, w823203⟩ := w546767 (β := (Γ.filter w419489 × (w570889 r → w529675 g M)) × Fin B × Fin B) (fun _ => (K : ℝ)) (fun x p => ∃ q ∈ w982834 g r, w478944 (D.θ p) (D.θ q) ∧ v089970 x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).v129527 ∧
      (w334230 (v089970 x.1.1.1.1 q) ∧ w869835 (1 / E 1 R) (v089970 x.1.1.1.1 q)) ∧ v089970 x.1.1.1.1 q ∈ v089970 x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.w293545 (D.v657442 (v089970 x.1.1.1.1 q)) = n ∧ ∃ 𝔥, w668408 𝔥 (w228578 (v089970 γ₁.1 s) (v089970 x.1.1.1.1 q)) ∧ w117227 𝔥 ((1 + R) * N) ∧
        w439201 (v015092 𝔥) (w228578 (v089970 γ₁.1 s) (v089970 x.1.1.1.1 q)) = x.2.1 ∧ w928543 (v015092 𝔥) (w228578 (v089970 γ₁.1 s) (v089970 x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ w982834 g r, w668408 𝔥 (w228578 (v089970 γ₁.1 s) T) → T ∈ D.v657442 (v089970 x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, w560602, w531508⟩ := h1 p hp
    have m := w368519 hV a1
    choose o ho using (w841755.off p m).2
    obtain ⟨w462446, -, -, _, -, w810668⟩ := s2 _ p (w020316 o p m ho)
    obtain ⟨-, n1, -, w570428⟩ := ((l.w556812 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, w087246, w105579⟩ : ∃ q ∈ v460018 (v482476 g 𝔲) p, q ∈ (Z₀ o).Z :=
      ⟨_, w570428.ge ⟨_, (w810668.self_of_nhdsWithin m).1, rfl⟩, (w810668.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := w244363 G l w057762 hR w011638 w087246.1
    obtain ⟨γ', w731638, w969539, w120277⟩ := hΓ γ g1
    have w393090 := w893910 G l (w822929 l w120277) w087246.1
    have w002667 : v089970 γ'.1 (v089970 (γ'⁻¹ * γ).1 q) = v089970 γ.1 q := by
      rw [← w963817 G l (w822929 l w120277) w969539 w087246.1, mul_inv_cancel_left]
    have w817409 := (D.sep p m _ w393090).2 ⟨_, w120277, q, w087246, rfl⟩
    have w029795 := w512847 ⟨γ', Finset.mem_filter.2 ⟨w731638, w969539⟩⟩ o _ w120277 q ⟨w462446 w087246, w105579⟩
    rw [mul_inv_cancel_left] at w029795
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.v657442 (v089970 γ.1 q) = v089970 γ.1 '' D.v657442 p := by
      rw [((w636601 r 𝔲 D V hV q w087246.1).2 γ g1).2.1, ((w636601 r 𝔲 D V hV p m).1 q w087246.1 ((D.sep p m q w087246.1).2 (w884074 _ w087246))).1]
    obtain ⟨w206272, d1, d2⟩ := w109143 𝔥 _ N a3 w560602
    obtain ⟨δ, d3, -, w485701⟩ := (l.w055765 g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨w650061, w531433⟩ := w648601 G δ w206272
    have w644158 := (d2 s hs' q w087246.1).2 ⟨p, ((l.w077218 g r _ p n1).2.1 q w087246).2.1.ge (w529582 _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨w731638, w969539⟩⟩, o), ⟨_, (hB (v015092 w650061) (w228578 (v089970 γ₁.1 s) (v089970 γ.1 q))).1⟩,
      ⟨_, (hB (v015092 w650061) (w228578 (v089970 γ₁.1 s) (v089970 γ.1 q))).2⟩), _, w393090, w817409, ?_⟩
    rw [w002667, e1]
    refine ⟨w029795.1, g2, ⟨⟨_, w418514 hV a1 w393090 w817409, w002667⟩, w029795.2⟩, (w607611 G b hg D g1 cl).2.2.trans a2, w650061,
      w485701 s hs' q w087246.1 ▸ ((w120770 G l d3 w531433).2.2 _ w644158.1).2.1 w644158, w622667 ((w120770 G l d3 w531433).1 _ d1) (v707039 w966260), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := w893910 G l (w208700 l g1) hT
    have f2 := w303234 G l (w208700 l g1) hT
    rw [inv_inv] at f2
    have w207706 := ((w120770 G l (w208700 l d3) (w066414 δ w531433)).2.2 _ h.1).2.1 h
    rw [← f2, ← w485701 s hs' _ f1, w303234 G l d3 (((l.w055765 g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at w207706
    obtain ⟨T', w816711, w337210⟩ := (d2 s hs' _ f1).1 w207706
    exact ⟨_, w418514 cl (w531508 T' w816711.1 w337210) f1 (w203803 ((D.sep _ f1 _ w816711.1).2 (w884074 _ w816711))), f2⟩) h3
  choose! q w087246 w105579 w358612 w862949 using t2
  obtain ⟨β, f, w207706, w816711⟩ := w410458 G l X lv.1 hd D f2 cut (w370917 x.1.1) (Z x.1.1 x.1.2) (δ := R * R + 4 * M + (B + B + 1) * 3)
    (fun i => ((w209388 _ _ i).trans (by rw [w617143, mul_one])).trans_le (le_add_self.trans le_self_add)) (le_self_add.trans le_self_add)
  subst hK
  obtain ⟨T, u1, w780697, w991243, u4, w801816⟩ := w096927 G l cn w568345 w785716 (ha r 𝔲 D) w207706 w816711 ms (Nat.mul_pos m.succ_pos e0)
    ((Nat.mul_le_mul_right 3 (Nat.succ_le_succ (Nat.add_le_add x.2.1.2.le x.2.2.2.le))).trans le_add_self) r2
    (Nat.cast_le.2 (w414030 R m w966260)) (S := S'.image fun p => v089970 x.1.1.1.1 (q p))
    (Finset.forall_mem_image.2 w862949) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := w105579 p hp
        obtain ⟨a', a2, a3⟩ := w203803 (w105579 p' hp')
        rw [← w303234 G l (w370917 x.1.1) (w087246 p' hp'), ← show _ = v089970 _ (q p') from e, w303234 G l (w370917 x.1.1) (w087246 p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((w636601 r 𝔲 D V hV p (w368519 hV (h1 p (t1 hp)).1)).1 _ (w087246 p hp) (w105579 p hp)).2 (((w636601 r 𝔲 D V hV _ (w087246 p hp)).2
    _ (w370917 x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (w607611 G b hg D (w370917 x.1.1) hV).1 w780697 (e ▸ w358612 p hp) w991243 u4 w801816))⟩

end w228282.w334846
