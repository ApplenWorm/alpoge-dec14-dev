import P.M17472
import P.M64438
import P.M02019
import P.M36729
import P.M79938

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w441269
open Matrix Complex Finset Lie
open W (w039537 w093127 v699051)
open w926680 (w871141 w373212 w697109 w651324 w524132 w472791)
open LT.A (w509195 w390467 w826265)
variable {Φ Ψ : ℕ → ℕ} {w608293 : ℕ}
theorem w319538 (g : w399838.w265480 Φ) (R j k : ℕ) (h : j < k := by omega) : Φ (Φ^[j] R) ≤ Φ^[k] R :=
  (Function.iterate_succ_apply' Φ j R).ge.trans (w399838.w424436.up g R _ _ h)
theorem w718507 {x n : ℤ} {a b : ℕ} (v : |x| ≤ a) (w : a + 1 ≤ b) (h : x = n ∨ x = n + 1) : |n| ≤ b := by
  rw [abs_le] at v ⊢
  omega
theorem w452934 {D : w063846} (a : v699051 D) {J} (x : J ∈ D.X) : J ≠ 0 := fun z => a.1 (by
  obtain ⟨Y, -, -, e⟩ := (L.w764984 _ _ J (connectedComponentIn_subset _ _ x)).2.2.2.2.2.1 _
    ((connectedComponentIn_eq x).le (mem_connectedComponentIn D.mem))
  rw [e, z, mulVec_zero])
theorem w385458 (g : w399838.w265480 Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {D : w063846} {E J m} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {K K' : w892880 ι}
    {β : Matrix ι (Fin m) ℂ} (h : w399838.w424436.w452652 w608293 E D J ρ) (b : w399838.w424436.w943200 w608293 β) (k : w399838.w424436.w943200 w608293 K) (k' : w399838.w424436.w943200 w608293 K') (i) :
    w399838.w424436.w452652 (Φ^[2] w608293) E D J (![ρ, w391106 ρ K K'] i) ∧ w399838.w424436.w943200 (Φ^[2] w608293) (![β, K' * β] i) := by
  have l := w399838.w424436.w389279 g
  have u := h.mono (w399838.w424436.up g w608293 0 2)
  exact Fin.forall_fin_two (p := fun i => w399838.w424436.w452652 (Φ^[2] w608293) E D J (![ρ, w391106 ρ K K'] i) ∧ w399838.w424436.w943200 (Φ^[2] w608293) (![β, K' * β] i)).2
    ⟨⟨u, b.mono (w399838.w424436.up g w608293 0 2)⟩, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun x => w399838.w424436.w047662 g (w399838.w424436.w774495 g h.1.1) (h.2.2.2.1.trans (l _)) (k'.mono (l _))
      (w399838.w424436.w047662 g h.1.1 h.2.2.2.1 (h.2.2.2.2 x) k)⟩, (w399838.w424436.w047662 g h.1.1 h.2.2.2.1 k' b).mono (l _)⟩ i
theorem w448817 (g : w399838.w265480 Φ) {D : w063846} (a : v699051 D) {J m} (x : J ∈ D.X) {ϱ : Fin D.n → w427199 m ℚ} {q : ℚ} (s : w399838.w224615 D w608293) (j : w399838.w424436.w734571 w608293 J)
    (l : m ≤ w608293) (r : ∀ k, w399838.w599178 w608293 (ϱ k)) (h : ((∑ k, J k • w093127 (ϱ k)) ^ 2).trace = q * (J ⬝ᵥ w825663 D.L ℝ *ᵥ J)) {N N' : ℕ} (u : N ≤ w608293)
    (v : N' ≤ w608293) : w399838.w123946 (Φ^[8] w608293) (q * N / N') := by
  have b := w399838.w424436.w244288 g s.1
  have w := fun j => w399838.w424436.up g w608293 0 j
  have n := fun j => (Fintype.card_fin _).trans_le (s.2.1.1.trans (w j))
  have c := fun j => (Fintype.card_fin _).trans_le (l.trans (w j))
  have z := (v286093.w716345 x).dotProduct_mulVec_pos (w452934 a x)
  rw [star_trivial, v286093.w928618, L.w805931, neg_pos] at z
  have X : w399838.w424436.w943200 (Φ w608293) (∑ k, J k • w093127 (ϱ k)) := fun p q => by
    rw [Matrix.sum_apply]; exact w399838.w424436.w229536 g s.1 (n 0) j fun k => w399838.w424436.w174985 (Rat.castHom ℝ) (r k p q)
  have t := w399838.w424436.w063907 g (b 5) (w399838.w060607.w758391 (w399838.w424436.w339864 g (b 2) (s := univ) (c 2) fun p _ => w399838.w424436.w047662 g (b 1) (c 1) X X p p) (w319538 g w608293 2 5))
    (w399838.w060607.w128281 (w399838.w424436.w229536 g (b 4) (s := univ) (n 4) (j.mono (w 4)) (w399838.w424436.w931953 g (b 3) (n 3) (w399838.w424436.w122134 g ⟨s.1, s.2.1⟩) (j.mono (w 3)))))
  have i : ∀ {N : ℕ} k, N ≤ w608293 → w399838.w123946 (Φ^[k] w608293) (N : ℚ) := fun k u => Int.cast_natCast (R := ℚ) _ ▸
    w399838.w060607.w511838 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 (u.trans (w k)))) (w399838.w424436.w583709 (b k))
  rw [div_eq_mul_inv]
  refine w399838.w424436.w063907 (F := Φ) g (b 7) (w399838.w424436.w063907 (F := Φ) g (b 6) (w399838.w424436.w661304 (Rat.castHom ℝ) Rat.cast_injective ?_) (i 6 u)) (w399838.w060607.w128281 (i 7 v))
  rw [show Rat.castHom ℝ q = _ from (eq_mul_inv_iff_mul_eq₀ z.ne).2 h.symm, sq]
  exact t
theorem w133440 (g : w399838.w265480 Φ) (pj : w399838.w424436.w785210 Φ) (mv : w399838.w424436.w042696 Φ) (tb : w251936) {D : w063846} (a : v699051 D) (b : w399838.w424436.w472791 w608293 D) : ∃ J ∈ D.X,
    ∃ (E : w559729) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : w290982 D.L J E A ⊤), w296332 E ∧ P.v359527 ∧ w399838.w424436.w467740 (Φ^[2] w608293) P ∧ r ≤ w608293 ∧
      w189047 A (Set.range P.μ) := by
  classical
  obtain ⟨sd, J, x, E, r, A, P, cm, F, w419095, r2, sp⟩ := b
  obtain ⟨w057762, -, -, sj⟩ := pj D w608293 J E r A ⊤ P ⟨sd.1, sd.2.1⟩ x cm sp
  replace sp := sp.mono (w399838.w424436.w389279 g w608293)
  have x' := connectedComponentIn_subset _ _ x
  have w379932 : D.X = v202846 D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := w755921 cm
  have w571971 : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.w391106, ((hp σ _).2 fun _ _ => rfl).2 h, w826265 P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.w653426 P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.w764984 _ _ J x').2.2.2.2.2.1 _ (w379932.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.w133764.1 w419095 r2 (Set.forall_mem_image.2 fun σ _ => w540829 P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, w571971 σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m, w609610, -⟩ := mv ⟨_, _, J, x'⟩ E r _ (w949345 P e) (Φ w608293) (w399838.w424436.w428210.2 ⟨.mono (w399838.w424436.w389279 g w608293) ⟨sd.1, sd.2.1⟩,
    sj L.w889875⟩) cm ⟨sp.1, fun i => sp.2 _⟩ (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (w464435 _ · _) (neg_neg _)).mp (Top.U.w480778 (h _ (w571971 σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, w826265 P k]
  refine ⟨J', w379932.ge y, E, r, _, P', cm, F', w609610, w057762.trans sd.2.1.1, m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, w571971 σ k, (neg_neg _).symm⟩]
theorem w618142 (ge : w399838.w424436.w961495 Φ Ψ) (tb : w251936) (lv : w249175) (cut : w602770) (w824893 : w316329) (w045892 : w395064) (gen : w802107) (w218610 : w399838.w424436.w785210 Φ) (mv : w399838.w424436.w042696 Φ)
    (w186730 : w399838.w424436.w788443 Φ) (w645499 : w399838.w424436.w573397 Φ) (psi : w399838.w424436.w600981 Φ) (w145038 : w399838.w424436.w167015 Φ) (w173557 : w399838.w424436.w275361 Φ) (sub : w399838.w424436.w676976 Φ) (w317477 : w399838.w424436.w460411 Φ) : w399838.w424436.w356848 Ψ := by
  intro D w608293 w563522 w044916 pS
  classical
  have w779923 := ge.1
  have w184345 := pS.w570199
  have w601501 := w399838.w424436.w244288 w779923 pS.1.1
  have ex := fun j (l : j < 99) => (w319538 w779923 w608293 j 99 l).trans (ge.v858917 w608293 99)
  obtain ⟨J, w513829, E, r, A, P, cm, F, sp, rR, ϖ, s, col, I', β₀, π, t⟩ := w133440 w779923 w218610 mv tb w563522 pS
  replace rR := fun j => rR.trans (w399838.w424436.up w779923 w608293 0 j)
  obtain ⟨sc, w169351, -⟩ := w186730 r A ϖ s col E 1 0 t.ws (fun i => ⟨one_mem _, by simp⟩) (fun _ _ _ => by simp) _ (w601501 2) (rR 2)
  replace sc := fun j (l : 2 < j) => sc.trans (w319538 w779923 w608293 2 j l)
  obtain ⟨o, N₀, w314287, ho⟩ := t.pr
  obtain ⟨p, hp⟩ := w755921 cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, w570428⟩ : ∃ n : w509195 → ℤ, (∀ σ τ : w509195, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ w938593 s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, w390467 P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, w826265 P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.w391106, w826265 P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  have nb : ∀ σ, |n σ| ≤ (Φ^[4] w608293 : ℕ) := fun σ => by
    obtain ⟨q, u⟩ := card_pos.1 (w314287.trans_eq (ho 0).2.symm)
    have := w570428 0 σ ⟨q, (mem_filter.1 u).1⟩ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 u).2.1⟩)
    have k := Top.U.box P (connectedComponentIn_subset _ _ w513829) σ
    have v : |q ⬝ᵥ P.μ σ| ≤ _ := w234091.w475849.w236842 (b := 1) (w169351 q (mem_filter.1 u).1) fun i => abs_le.2 ⟨k.1 i, k.2 i⟩
    have w := (w399838.w693945.ad (w601501 3) (w399838.w693945.v665522 (w601501 3) (j := 0) (rR 3) ((mul_one _).trans_le (w319538 w779923 w608293 2 3))) (w399838.w693945.w220534 (w601501 3) (a := 1) (by decide))).trans
      ((w399838.w424436.w476376 w779923 _).trans (w319538 w779923 w608293 3 4))
    exact w718507 v w this
  obtain ⟨η, hη, ρ, m, w566685, β, ϱ, ψ, a, z, M, w398963, sh, sβ, w151122, w537118, sz⟩ := w145038 D _ J E r A P ϖ s col n (w399838.w424436.w959608 (w399838.w424436.up w779923 w608293 0 4) pS.1)
    (sp.mono (w399838.w424436.up w779923 w608293 2 4)) (sc 4 (by decide)) (fun p u i => (w169351 p u i).trans (Int.ofNat_le.2 (w319538 w779923 w608293 2 4))) nb w513829 cm F t.ws n1
  replace w566685 := fun j (l : 4 < j) => w566685.trans (w319538 w779923 w608293 4 j l)
  have cs := fun j (l : 2 < j) => (Fintype.card_coe s).trans_le (sc j l)
  have w236842 := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, w079641⟩ := lv r A ϖ s col E η P.μ t.ws hη w236842
  have w902116 := fun j => (w186730 r A ϖ s col E η P.μ t.ws hη w236842 _ (w601501 j) (rR j)).2.2
  replace w645499 := fun I I' β π => w645499 r A ϖ s col E η P.μ t.ws hη w236842 _ I I' β π (w601501 5) (rR 5) (sc 5 (by decide)) (sh.mono (w319538 w779923 w608293 4 5))
  replace psi := psi r A ϖ s col E η P.μ t.ws hη w236842
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : w892880 s), w558391 J E h ν (v817012 A ϖ s col univ) ρ β ϱ ψ a z n →
      w022185 E h ν (v817012 A ϖ s col univ) K K' → ∀ i, w558391 J E h ν (v817012 A ϖ s col univ) (![ρ, w391106 ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (w824893 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', w821985, w661719, w456038, -, w303567, w824431⟩ := w645499 univ I' β₀ π t.w130284
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.w744206.1).2 _ _ K K' (fun i => (w079641 _ _ _ t.w130284 i (π i)).1) (w456038 _ subset_rfl) w303567 w563522 w044916 w184345
  have w618418 := two ρ β K K' M (w456038 _ subset_rfl)
  have ad : ∀ i, w691908 (![ρ, w391106 ρ K K'] i) (w514042 (w938593 s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (w824893 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (w618418 i)).2.1 (v424999 (w938593 s (I' i) (π i))) fun p q => by
    rw [v424999, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have s2 := fun i => (w385458 w779923 (w398963.mono (w319538 w779923 w608293 4 6)) (sβ.mono (w319538 w779923 w608293 4 6)) (w821985.mono (w319538 w779923 w608293 5 6)) (w661719.mono (w319538 w779923 w608293 5 6)) i).imp
    (w399838.w424436.w452652.mono (Function.iterate_add_apply Φ 2 6 w608293).ge) (w399838.w424436.w943200.mono (Function.iterate_add_apply Φ 2 6 w608293).ge)
  have w994666 := fun k => w173557.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (w601501 5) (cs 5 (by decide)) (w566685 5 (by decide)) (sβ.mono (w319538 w779923 w608293 4 5))
    ((w398963.2.2.2.2 k).mono (w319538 w779923 w608293 4 5)) (M.w687699 k)
  have p1 := fun i => w045892 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (w618418 i) _ _ _ _ N₀ _ (w079641 _ _ _ t.w130284 i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (w570428 i) ((ho i).2 ▸ (w079641 _ _ _ t.w130284 i (π i)).2 o (ho i).1)
  obtain ⟨-, -, w087246, w105579, w358612, w862949, w343697⟩ := w824893 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (w456038 _ subset_rfl) (w824431 col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.w825663
  have w966260 : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.w780557 o).imp fun _ => mem_filter.2)
  have sq := w448817 w779923 w563522 w513829 (w399838.w424436.w959608 (w399838.w424436.up w779923 w608293 0 6) pS.1) (w398963.2.1.mono (w319538 w779923 w608293 4 6)) (w566685 6 (by decide)) (fun k => w399838.w424436.w943200.mono (w319538 w779923 w608293 5 6) (w994666 k))
    (w498094 hq J) ((ho 0).2.ge.trans ((card_filter_le _ _).trans (sc 6 (by decide)))) ((card_filter_le s fun m => wt A ϖ m o = 1).trans (sc 6 (by decide)))
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 w966260 sq
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, w039537 (τ i) y = y → ∀ v ∈ D.pp y, w039537 (τ i) v = v →
      ((∑ k, v k • w093127 (ϱ k)) ^ 2 * w093127 (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 w780697 v w991243 u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 w780697).2 v w991243 u4), w498094 hq]
    push_cast
    ring⟩
  suffices S : ∀ i, ∃ H φ c y' t', w399838.w424436.w538744 (Ψ w608293) D (τ i) H φ c ∧ w399838.w424436.w989857 (Ψ w608293) H y' t' ∧ ∀ j, ∃ H' φ' c' e', w399838.w424436.w538744 (Ψ w608293) H (t' j) H' φ' c' ∧
      e' * e i = e' ∧ (∀ b ∈ w697109 ϱ a φ, b * w871141 e' = w871141 e' * b) ∧ w399838.w424436.w938946 (Ψ w608293) ϱ ψ a (w039537 φ y' + c) (φ * φ') e' from
   ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨⟨⟨c, ⟨⟨w087246, w105579, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, w513829, fun i => (c.inv i).2.2.2, c.tr⟩, w358612⟩, w862949,
    fun i => (p1 i).2.1, g2, fun i => let ⟨H, φ, c, y', t', a, b, d⟩ := S i
      ⟨H, φ, c, y', t', a.1, b.1, fun j => let ⟨H', φ', c', e', u, v, w, x⟩ := d j; ⟨H', φ', c', e', u.1, v, w, x.1⟩⟩⟩,
    c, pS.mono (ge.v858917 w608293 0), w398963.2.1.mono (ex 4 (by decide)), fun i => w399838.w424436.w943200.mono (ex 8 (by decide)) (w173557.1 _ _ _ _ _ _ _ _ (w618418 i).w744206.1 _ _ _ (s2 i).1 (ad i))⟩,
    ⟨(w566685 5 (by decide)).trans (ge.v858917 w608293 5), fun k => w399838.w424436.w943200.mono (ex 5 (by decide)) (w994666 k), w399838.w424436.w943200.mono (ex 4 (by decide)) w151122, w399838.w424436.w943200.mono (ex 4 (by decide)) w537118, sz.mono (ex 4 (by decide)), fun i =>
      w399838.w424436.w943200.mono (ex 8 (by decide)) (w173557.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (w618418 i) _ _ _ (w601501 8) (cs 8 (by decide)) (w566685 8 (by decide)) (s2 i).2 (fun p q => by
        rw [v424999, diagonal_apply]
        split_ifs
        exacts [w399838.w424436.w428646 (w601501 8), w399838.w060607.w031921 (w399838.w424436.w583709 (w601501 8)), w399838.w060607.w031921 (w399838.w424436.w583709 (w601501 8))]) (he i))⟩, S⟩, w343697, _, pr.1,
    w399838.w060607.w758391 sq ((Function.iterate_add_apply Φ 8 6 w608293).ge.trans (ge.v858917 w608293 14)), pr.2⟩
  intro i
  have lv := (w079641 _ _ _ t.w130284 i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2', w624511, w886459, R, w582906⟩ := sub _ _ _ _ _ _ _ _ (w618418 i).w744206.1 _ _ _ _ (s2 i).1 lv (w902116 8 _ _ _ t.w130284 i) (ad i) (c.inv i).1 (c.inv i).2.2.2 w044916
  obtain ⟨k, g, β', t1, t2⟩ := t.w857745 i
  obtain ⟨G, G', w601798, w085784, w456038, w475049, w303567, -⟩ := w645499 _ _ β' 0 t1
  obtain ⟨u1, w780697⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', w277002, w747348⟩ := w780697 _ _ G G' (fun j => (w079641 _ _ _ t1 j 0).1) (w456038 _ subset_rfl) w303567 s1.1.hom.1 w624511 w886459.w570199
  obtain ⟨U', un⟩ := psi _ _ _ _ g (w601501 11) (sc 11 (by decide)) (le_trans (by
    simpa using Fintype.card_le_of_injective g fun u v e => by_contra fun d => by
      have := congrFun (congrFun t2.w133764.1 u) v
      rw [submatrix_apply, e, t.ws.two, CartanMatrix.A, of_apply, if_neg d] at this
      split_ifs at this <;> omega) (rR 11)) t2 (t1.sub 0).2
  rw [← Function.iterate_succ_apply' Φ] at un
  have w407511 := fun j => (w385458 w779923 (w582906.mono (w319538 w779923 w608293 8 10)) ((s2 i).2.mono (w399838.w424436.up w779923 w608293 8 10)) (w601798.mono (w319538 w779923 w608293 5 10))
    (w085784.mono (w319538 w779923 w608293 5 10)) j).imp (w399838.w424436.w452652.mono (Function.iterate_add_apply Φ 2 10 w608293).ge) (w399838.w424436.w943200.mono (Function.iterate_add_apply Φ 2 10 w608293).ge)
  have M' := two _ _ G G' (w618418 i) (w456038 _ (subset_univ _))
  have w681963 := he i
  generalize ![ρ, w391106 ρ K K'] i = ρ at M' R u1 w277002 w747348 w582906 w407511
  generalize ![β, K' * β] i = β at M' w681963 w407511
  have w215507 : ∀ j, w399838.w424436.w452652 (Φ^[12] w608293) E H J' (![ρ, w391106 ρ G G'] j ∘ₗ (w871141 φ).mulVecLin) := Fin.forall_fin_two.2 ⟨(w407511 0).1, (w407511 1).1⟩
  have all : ∀ j, w254209 H J' E h ν (v817012 A ϖ s col (I' i)) (![ρ, w391106 ρ G G'] j ∘ₗ (w871141 φ).mulVecLin) ∧ w691908 (![ρ, w391106 ρ G G'] j ∘ₗ
      (w871141 φ).mulVecLin) (w514042 (w938593 s (univ.image g) 0)) (τ' j) ∧ w987681 (![β, G' * β] j) (v424999 (w938593 s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, w277002, w681963⟩, u1 G G' (w456038 _ subset_rfl), w747348, ?_⟩
    have w674330 := (w456038 _ subset_rfl).inv.1
    show G' * β * w871141 (e i) = v424999 (w938593 s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * w871141 (e i) = _ from w681963, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← w674330, ← mul_assoc, mul_assoc G', w475049 _ lv.w942729.2.2, ← mul_assoc,
      mul_eq_one_comm.1 w674330, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1.mono (ex 8 (by decide)), ⟨c', w886459.mono (ex 8 (by decide)), w582906.2.1.mono (ex 8 (by decide)), fun j => w399838.w424436.w943200.mono (ex 12 (by decide))
    (w173557.1 _ _ _ _ _ _ _ _ (all j).1 _ _ _ (w215507 j) (all j).2.1)⟩, fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, w196975, v1, -, -, -, R'', -⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ _ (w215507 j) (w079641 _ _ _ t1 j 0).1 (w902116 12 _ _ _ t1 j) b (c'.inv j).1 (c'.inv j).2.2.2 w624511
  obtain ⟨e', w247127, w187560, w850106⟩ := w317477 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) _ H H' φ (φ * φ') J' w196975 _ _ _ U' (e i) (w601501 12) (cs 12 (by decide)) (w566685 12 (by decide)) (w407511 j).2 R' (by
    rwa [show w871141 (φ * φ') = w871141 φ * w871141 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1.mono (ex 12 (by decide)), w247127, w187560, s2'.symm ▸ w850106.mono (ex 12 (by decide))⟩
end w581521.w441269
