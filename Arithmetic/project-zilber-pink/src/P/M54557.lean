import P.M05127
import P.M37834
import P.M79768

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w612598.Q
open Matrix Complex Asymptotics w581521.Z.v080436
open w692049 (v166931 w962158 w277309 v558972)
open W (Le v413262 w039537)
open E (w870640)
open w581521.w234091 (w917721 w125699 w608540 w587449 w641549)
theorem w142958 (S : w911996) (pf : w682469) (w163234 : w722469) (w945489 : w844203) (w902666 : w715576) (cls : w447711) (w754151 : w397094) {D : w063846} {c : ℕ} (hc : w399838.v683949.C.w897115 S D c) :
    w399838.v683949.C.w786723 S D (2 * D.n ^ 2 + 2 * c + 4) := by
  replace hc := fun y a => hc y a
  refine fun X B N k x y p v E n w m ψ lv w899098 w761905 ho hX w858269 st h o w641148 => by_contra fun ne => ?_
  generalize S.C D = C at hc w899098 w761905 ho st h o
  obtain ⟨w314287, w447294, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (w462446 C).full
  have w589363 : ∀ i, D.w387038 N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(w462446 C).w499379 i, fun γ g => (w624951.P.w854350 wt i).2 γ (w234091.w912113 w447294 g)⟩
  obtain ⟨r, w575353, w391106⟩ := w945489 D C N k₀ w314287 w447294 wt
  obtain ⟨e, f, e0, w357546, hf⟩ := w902666 D _ (C.θ 3) N k₀ w n B ψ w589363 h r w575353
  obtain ⟨cl, s, s1, s2, w624511⟩ := cls D p E N v.hp.1 cp
  have nz := (w462446 C).model.ne
  have w125775 : ∀ g ∈ w056596 D p E N, w039537 g y ∈ D.X := fun g q => q.1.2 y w761905.1
  have ac : ∀ (γ : w473129 D.n) g, w039537 (w277309 γ.1 * g) y = v089970 γ (w039537 g y) := fun γ g => (w873907 (w430843 γ) g y).trans (w442933 γ _)
  obtain ⟨-, j, -, w926895, -⟩ := st 0 0 0 ⟨(w964983.P.w902096 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have w465394 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le w926895)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w214124 := ho.1
  have := pf p v k _ _ s (fun g => f (w039537 g y)) (fun g => C.θ 3 (w039537 g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) w761905.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (w125775 g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (v952775 (ρ := r * e) (by positivity) w465394 n.cast_nonneg w.cast_nonneg w858269 d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ w465394.le (by linarith) _))) ?_).not_gt w641148
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (w125775 g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (w234091.w912113 w447294 a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y w761905.1 X g _ w214124 ⟨nz y w761905.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.w249835.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := w538610 C w761905 hσ
  obtain ⟨u₀, w858191⟩ := w538610 C w899098 hσ
  have w209388 := hσ _ w761905.2.2.1
  obtain ⟨f', w605472, hf'⟩ := w391106 σ y y u _ _ f w209388 mu w357546 fun x q => (hf x q).1
  generalize r * (e * n * w) = K at w357546 w605472 hf hf' ⊢
  obtain ⟨x', w093127⟩ := w069986 C w314287 w447294 mu x w899098.1
  obtain ⟨γ, g, rfl, cg⟩ := w700363 C w314287 w093127 w858191
  obtain ⟨v', w998745, w321856⟩ := w093127
  obtain ⟨α, j, a1, a2, a3, w560602, l⟩ := st K _ f' ⟨w605472.1, fun x q => by
      obtain ⟨x₁, w093127⟩ := w069986 C w314287 w447294 mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ w093127
      exact w854173 v ((congrArg₂ (Le _ K) t2 t1).mpr (w196144 (w280878 (hf _ (C.wf _ _ _ _ w093127.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [w605472.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.w856118.w367788 w589363 a q))]; rfl⟩
    (w163234 D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      w314287 w447294 w209388 w998745 (fun i => by cases i; exacts [⟨w357546, w605472⟩, ⟨w638585 (w589363 _) K, w638585 (w589363 _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, w917721 b w321856⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (w308752 g w899098.1)).2.2 m fun δ a => by
        rw [← w964983.P.w963817]
        refine o _ (mul_mem (w234091.w912113 w447294 a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, w858191⟩ (w917721 (w587449 w608540 ?_) cg)
        simpa using w587449 (w751940 a) (w608540 (A := γ.1))))
  obtain ⟨g', q, w093127⟩ := w754151 D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, w560602⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := w624511 g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ w093127
  have n1 := nz _ (w125775 _ q)
  rw [ac, Z.w856118.w367788 w589363 a (w125775 _ (s2 q₀))] at t1 n1
  rw [ac, w357546.2 δ a _ (w125775 _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm
end w581521.w612598.Q
namespace w581521.w612598.Q
open Matrix Complex w581521.Z.v080436
open w692049 (w793557 v080436 v166931 v155653 w277309)
open W (w039537 v413262)
open w209888 (w271790 w518530 w806778)
theorem w262957 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (S : w911996) (w967231 : w873567.w653093) (w902406 : w873567.w079843) (pl : w116636) (cls : w447711) (w614456 : w926680.w727806) {D₀ : w063846} (cr : w926680.v782114 D₀)
    {n c₁ c₂ c₃ : ℕ} (_ : D₀.n ≤ w608293) (_ : c₁ ≤ w608293) (_ : c₂ ≤ w608293) (_ : c₃ ≤ w608293) (w574703 : w399838.v683949.C.w754807 S D₀ n c₁) (aux : w399838.v683949.C.w266818 S n c₂)
    (lp : w399838.v683949.C.w786723 S D₀ c₃) : ∃ c ≤ w399838.A 30 w608293, w399838.v683949.C.w191720 S D₀ n c := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨w233500, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, _, he⟩ : ∃ e ≤ w399838.A 20 w608293, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + w524152 U (w568150 c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (w399838.w693945.w818637 ((4 * .X ^ 2 + .X + w524152 .X (w568150 c₂ .X + 1)) ^ c₂)).imp fun e h => ⟨h.1.trans (by
      simp only [w524152, w568150, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; repeat' first | exact w399838.w693945.v381367 (by with_reducible assumption) | exact w399838.w693945.up (by with_reducible assumption) | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495), fun U q => le_of_eq_of_le ?_ (h.2 U q)⟩
    simp only [w524152, w568150, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  have w925231 : 2 * D₀.n ^ 2 ≤ w399838.A 2 w608293 := by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
  generalize 2 * D₀.n ^ 2 = a at cls w925231
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 w457624 w322294 w978985 w254554 _ cp hX st st' w085426 w124419
  obtain ⟨w563522, w807418, lv, w468464, w234606, w053395, ι, Y₀, w269210, w369714, hA⟩ := id s0
  have w165078 : ∀ q, M.Coprime q → v080436 q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have w659460 := w165078 p (Nat.coprime_mul_iff_right.1 cp).1
  have w256362 := w165078 p' (Nat.coprime_mul_iff_right.1 cp).2
  have w465394 := w970450 st
  obtain ⟨w870515, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨w800122, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 w659460.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 w256362.2.2
  have fin : ∀ Q : w295602 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (w039537 (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ w518530 D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ w715738 A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (w124419 (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [w485342 (m₁ (a α i)) (m₂ (a' α i)), w485342 (w290344 w465394) (w290344 w465394)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, w241452.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! w641148
  have w916375 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (w058720 w468464 (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans w468464)) l')
  rw [pow_mul, pow_mul] at w641148
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at w641148 w916375
  push_cast at w916375
  have w381392 : 0 ≤ a * X := by positivity
  have w637178 : X ≤ U := (pow_one X).symm.trans_le (w916375 X 1 (by linarith) (by linarith) (by omega))
  have w851666 := w468464.trans w637178
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, w846178, ch, w₁, w₂, lw, pb⟩ := w574703 D ι Y₀ w563522 w807418 w269210
  have w535036 : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (w916375 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have w708880 := w535036 w (le_self_add.trans em.pos.2.2.2.2)
  have w560085 := w535036 r (le_add_self.trans em.pos.2.2.2.2)
  have w425896 := w535036 w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ w056596 D₀ p E (M ^ 3), w497977 ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨w747348, w583709⟩ := w492764 (hA α i).1 lv.1 (hA α i).2.1 (w440266 q) dg
    obtain ⟨p1, p2, w042049, -, f, w182631, w682313, w734003⟩ := pb _ _ w747348 w583709 (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, w042049, by linarith, f, w182631, w682313, fun i => w339806 (w734003 i) (w916375 _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have w043532 : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ w056596 D₀ p E (M ^ 3) → ↑t ⊆ w056596 D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(w715738 A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := w241452.1 m
    rw [w528135]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have w802905 : ↑({1} : Finset (w427199 D₀.n ℚ)) ⊆ w056596 D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ w290344 w465394
  obtain ⟨Ξ, w844941, i0, w674330, w399631, w646064⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (w039537 · x) ⊆ Ξ ∧ w715738 A {1} s₁ y ⊆ Ξ ∧ w715738 A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (w039537 · x) ∪ w715738 A {1} s₁ y ∪ w715738 A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x w322294.1.1) fun m => w043532 w802905 m₁ w978985.1.1 m) fun m => w043532 m₁ m₂ w254554.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, w225107 w468464 w053395 w870515 n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (w788905 _ _ _ _))) (w788905 _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, w130284, wr⟩ := ch Ξ w844941
  have w702372 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at w646064
  replace w130284 := w961937 w130284 (w916375 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := w917843 w130284
  have hp : ∀ b ∈ A.image (w039537 · x), v413262 (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (w290344 w465394))).1 x w322294.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact w306998 (hs _ (w844941 (i0 m)) _ (this (w848586 em (w844941 (i0 m))) (w869917 w322294.1.1 w322294.2.1)))
      (by nlinarith [mul_le_mul w425896 w637178 (by linarith) (by linarith)])
  obtain ⟨K, K0, F, w461042, w012489, w278090, w107538, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h w807418 ⟨⟨r, _, z, (w535036 _ le_rfl).trans UY, em, w846178,
    w961937 w130284 UY⟩, wr, lv, by linarith, by linarith, w844941, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (w715738 A s₁ s₂ x') d Z R (w524152 w (⌊w568150 c₂ U⌋₊ + 1)) 0 hp
    (w085426.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ w568150 c₂ U by rw [w568150]; positivity)
        have := ZX.trans w637178
        have : 0 ≤ w568150 c₂ U := by rw [w568150]; positivity
        simp only [w524152]
        push_cast
        gcongr) (he U w851666)) d.cast_nonneg) w641148)
  have w541791 : ∀ α ∈ A, ∀ δ ∈ D₀.w499190 (M ^ 3), ∃ γ ∈ Γ, ∀ (g : w427199 D₀.n ℚ) u, w039537 (α * (w277309 δ.1 * g)) u = v089970 γ (w039537 (α * g) u) :=
    fun α i δ q => ((w967231 D₀ D n X Γ M A w233500 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, w528135, w341227]⟩
  have w257478 := (w902406 D).2.2 Γ lv.2.2.2 _ F w461042
  have w411932 : ∀ {q} (u : w793557 q) (t₀ t₁ : Finset (w427199 D₀.n ℚ)) u₀ u₁ (j : ℕ), v080436 q (M ^ 3) → w806778 S M 𝒢 k X u₀ → w806778 S M 𝒢 k X u₁ →
      v155653 (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ w056596 D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.w499190 3,
        ∃ δ ∈ D₀.w499190 (M ^ 3), ∃ g' ∈ t₀, w277309 γ.1 * g * w277309 γ⁻¹.1 = w277309 δ.1 * g') →
      (∀ g ∈ w056596 D₀ q E (M ^ 3), ∃ δ ∈ D₀.w499190 (M ^ 3), ∃ g' ∈ t₁, g = w277309 δ.1 * g') → w715738 A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, v166931 D F (w039537 (α * g) u₀) ((K + j) * (⌊w568150 c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, v166931 D F (w039537 (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 w391106 w460362 sub o α i
    by_contra! no
    obtain ⟨k', G, w265582, w605166, w327731, w043592, w276529⟩ := w107538 j (w715738 {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := w241452.1 m
      sub (w241452.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := w241452.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G w605166.1.1
      ((w614456 _ _ _ _ _ _ _ _ _ _ z one_pos w327731).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊w568150 c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.w249835.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, w136914⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := w457624 γ c (w583846 lq.1 𝒢 (w136914 _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := w391106 g m γ c
        obtain ⟨γ₁, c2, e1⟩ := w541791 α i δ c1
        have w125775 := (pb α i g' (m0 m')).1.2 _ (w308752 c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (w308752 c p0.1.1)).2 _ (w276529 _ w125775 _ ((w257478 γ₁ c2 _ w125775 _).1 ?_))
        have := (w257478 γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change v166931 D F (v089970 γ₁ (w039537 (α * g') _)) _
        change v166931 D F (v089970 γ' (w039537 (β * g) _)) _ at this
        rwa [← e1, ← e', ← w341227, ← w528135, Matrix.mul_assoc, Matrix.mul_assoc, w745033, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, w528135, w341227]) (by
        push_cast
        simp only [mul_one]
        exact w006725 w851666 (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (w916375 _ _ E.cast_nonneg (by linarith) (by omega)))) w265582
          (w535036 w₁ (le_self_add.trans lw)) w425896 (w916375 _ _ (by positivity) (by linarith) (by omega)) w560085)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := w460362 g c
    obtain ⟨δ', c2, g', m', e'⟩ := w391106 g₀ m δ⁻¹ (w234091.w912113 lq.2.1 (inv_mem c1))
    obtain ⟨γ, w915672, e1⟩ := w541791 α i _ (mul_mem c1 c2)
    have mm := w241452.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := w039537 (α * g' * g₁) u₁)⟩
    have e2 : w039537 (α * g₀) (w039537 (w277309 δ.1 * g₁) u₁) = v089970 γ (w039537 (α * g' * g₁) u₁) := by
      rw [w528135 (α * g'), ← e1, w418333, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (w277309 δ.1),
        ← Matrix.mul_assoc (w277309 δ.1), show w277309 δ.1 * w277309 δ⁻¹.1 = 1 from w658983 δ, Matrix.one_mul, w528135 (w277309 δ.1), ← w528135,
        Matrix.mul_assoc]
    have := w605166.2 γ⁻¹ (inv_mem w915672) _ (w308752 (lv.2.2.2 w915672) (w844941 (sub (w241452.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [w234091.w303234, ← e2, show G (w039537 (α * g₀) (w039537 (w277309 δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact w043592 _ mm this
  obtain ⟨w264715, l, fr, q⟩ := fin (v166931 D F · (w * K)) (w411932 v' s₁ s₂ y x' _ w256362 w978985 w254554 st' m₁ n₁
    (fun g m γ c => e₁ _ (w800122 g (m₁ m) γ c).1) e₂ w399631 fun α i => by
      obtain ⟨_, m, o⟩ := w411932 v {1} s₁ x y ((K + w * K) * (⌊w568150 c₂ U⌋₊ + 1) + w * K) w659460 w322294 w978985 st w802905 (Nat.one_le_pow _ _ w465394)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← w418333, mul_inv_cancel, Matrix.mul_one]⟩) e₁ w674330
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [w524152]; ring)).mp (w012489 _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := w278090 w264715 (fun b m => ⟨1, one_mem _, b, (q b m).2, (w964983.P.v834731 b).symm⟩) l fr
  exact o (q b m).1
end w581521.w612598.Q
