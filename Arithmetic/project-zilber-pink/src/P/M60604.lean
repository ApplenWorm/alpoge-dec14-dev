import P.M35841
import P.M51132
import P.M19108
import P.M04868
import P.M45552

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.Z.w260728
open w581521 w581521.Z w581521.H Matrix MvPolynomial
open w810138.F (w340002 w071643)
open w810138.w250134 (w418758 Indep)
open w328453 (v568754 w046264 w218667)
attribute [local irreducible] A

theorem w467199 (h0 : w228282.w642562.v019152) (p1 : w810138.F.w047994) (s1 : w810138.w250134.w047994) (w624511 : w810138.w250134.w645496) (sec : w283504) (w425014 : w521597) (ib : w063370) (w733344 : w120858) :
    w260925 := by
  intro w814766 hn eq sp w057762 w398810 w085426 w222901 s κ _ η I R b n pre ι _ J k _ y n' hI ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, le, w586492, H, H0⟩ hy ind hk
  classical
  obtain ⟨δ, S⟩ := w328453.w612853 η I pre.1
  have w980156 := (w042251 pre.1).trans n
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ i * e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * E * s + s + 1 := ⟨_, rfl⟩
  have nm := v952775 b le w980156 hE ht
  have B : ∀ j, w524132 (A j R) := fun j => w367014 b (w214441 j R)
  have w141433 : ∀ i j k, i + j ≤ k → A i (A j R) ≤ A k R := fun i j k h => (w541192 i j R).trans_le (w599283 h R)
  obtain ⟨w809109, fr⟩ := w222901 ℂ κ s (A 1 R) δ η I (B 1) (n.trans (w214441 1 R)) S (pre.mono (w214441 1 R)).2 (t * i + 1) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = w046264 δ (Set.range η ∪ Set.range η⁻¹) (t * i + 1) := ⟨_, rfl⟩
  rw [← hL, ← w160126] at w809109 fr
  have : Fintype L := (hL ▸ S.w861866 _).fintype
  replace w809109 : ∀ j, 2 ≤ j → Fintype.card L ≤ A j R := fun j l => (Nat.card_eq_fintype_card.ge.trans w809109).trans (w599283 l R)
  let π : κ → L := fun c => ⟨η c, hL.ge (w328453.mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  let ξ : L → ℂ := fun a => RingHom.id ℂ a
  choose fa fb f1 f2 w207706 w816711 using fun q : L => fr q q.2
  have w066048 : v930451 (A 8 R) ξ (π ∘ I) := ⟨pre.1, fun q => (eq s κ η I _ (B 3) (n.trans (w214441 _ _)) (pre.mono (w214441 _ _)) q
    (w318323 (K.w621070 (B 2) (n.trans (w214441 _ _)) (w888700 (f1 q)) (w888700 (f2 q)) ((w053718 _ _).trans_ne (w207706 q))
      (by rw [w053718, w053718]; exact w816711 q)) (w141433 1 2 3 le_rfl))).mono (w141433 _ 3 8 (by omega))⟩
  obtain ⟨g, f, g1, nz, w810378⟩ := w328453.w873203 (RingHom.id ℂ) π (I := I) (η := η) sec S hL.ge (fun c => .inl ⟨c, rfl⟩) w066048.v072991 rfl w586492 H H0
  rw [← hE] at w810378
  have u0 : (π (J c₀)).1 = 1 := hc₀
  obtain ⟨a₀, a0, b₀, w277002, w779923, hz⟩ := w328453.w075368 (RingHom.id ℂ) p1 w425014 ib S hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz w810378
  have pr := (p1 L w340002 ξ).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have w412565 := w599283 (show 1 ≤ 8 by omega) R
  have w485162 := w599283 (show 8 ≤ 10 by omega) R
  obtain ⟨a₁, b₁, d1, d2, w747348, e1⟩ := w057762 s L ξ _ _ (B 8) (w809109 8 (by omega)) w066048 a₀ b₀ (|C| ^ t) w277002 fun y hy u => (w779923 y hy u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity))
  let G : Set L × L × L × L → MvPolynomial L ℂ := fun u => X u.2.1 ^ t * X u.2.2.1 ^ E * X u.2.2.2 ^ (m * t + E)
  obtain ⟨a₂, b₂, p2, w042049, w570428, hQ⟩ := w398810 s L ξ _ _ (B 10) (w809109 10 (by omega)) (w066048.mono w485162) {u // ∃ Q, w387077 ξ (a₁ * G u) b₁ u.1 Q} a₁ b₁
    (fun u => G u.1) (fun u => u.1.1) ((w074208 (B 9) (w809109 9 (by omega))).trans (w141433 1 9 10 le_rfl)) (d1.trans (w141433 _ 8 10 (by omega)))
    (d2.trans (w141433 _ 8 10 (by omega))) (fun c => (pr.mem_or_mem c).elim (fun c => (pr.mem_or_mem (by
      have := add_mem e1 (Ideal.mul_mem_right b₀ _ c)
      rwa [sub_add_cancel] at this)).elim a0 w747348) w747348) fun u => ⟨w229669 (B 10) s1 _ _ _ (by omega), u.2⟩
  have w458235 := w141433 40 10 60 (by omega)
  replace p2 := w456392 p2 w458235
  replace w042049 := w456392 w042049 w458235
  have w072722 : ∀ {P : MvPolynomial L ℂ}, v071449 (A 60 R) P → eval ξ P = 0 → P ∈ w071643 w340002 ξ := fun p u =>
    Ideal.subset_span ⟨fun m => w476998 (p.2 m), u⟩
  choose Q w087246 w105579 w358612 using w066048.2
  have w545244 : ∀ j ≤ 63, Indep ((fun j => (y j : ℂ)) ∘ I) (A 7 (A j R)) := fun j l => w919055.1 (w821296 ind (w141433 7 j 70 (by omega)))
  obtain ⟨y', -, e', u1⟩ := (pre.mono (w214441 2 R)).ext eq (B 2) (n.trans (w214441 _ _)) (P := fun q : L => map (algebraMap ℤ ℂ) (fb q))
    (fun q => ⟨w888700 (f2 q), (w053718 _ _).trans_ne (w207706 q)⟩) sp (w809109 2 le_rfl) id rfl hy (w545244 2 (by omega))
  obtain rfl : y' = fun j => (y j : ℂ) := e'
  have w761018 := (v715385 (B 59)).trans (w141433 1 59 60 le_rfl)
  have w455006 := (v715385 (B 65)).trans (w141433 1 65 66 le_rfl)
  obtain ⟨x, hx, ex, w093729⟩ := (w066048.mono (w599283 (show 8 ≤ 60 by omega) R)).ext eq (B 60) (w809109 60 (by omega))
    (P := fun o : Option (Option L) => o.elim a₂ fun o => o.elim b₂ fun q =>
      map (algebraMap ℤ ℂ) (rename (fun o : Option _ => o.elim q (π ∘ I)) (pderiv none (Q q))))
    (Option.rec ⟨p2, fun u => w570428 (Ideal.mul_mem_right _ _ (w072722 p2 u))⟩ (Option.rec ⟨w042049, fun u => w570428 (Ideal.mul_mem_left _ _ (w072722 w042049 u))⟩
      fun q => ⟨w456392 (w576575 (B 8) s1 w624511 (w087246 q) _ _) (w141433 1 8 60 (by omega)), ((w053718 _ _).trans (w788286 ξ q _)).trans_ne (w358612 q)⟩)) sp
    (by have := w809109 59 (by omega); have := K.P.v224196 (B 59) (k := 2); rw [Fintype.card_option, Fintype.card_option]; omega)
    π rfl hy (w545244 60 (by omega))
  have w890725 : ∀ q, x q ∈ k := fun q => by
    have := w068788 hx (X q * rename π (fb q) - rename π (fa q)) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]; exact sub_eq_zero.2 (w816711 q))
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, ex, sub_eq_zero] at this
    rw [eq_div_of_mul_eq ((w053718 _ _).symm.trans_ne (u1 q)) this, ← w973183, ← w973183]
    exact div_mem (Subtype.prop _) (Subtype.prop _)
  obtain ⟨Y, rfl⟩ : ∃ Y : L → k, x = fun q => (Y q : ℂ) := ⟨fun q => ⟨_, w890725 q⟩, rfl⟩
  obtain rfl : y = Y ∘ π := funext fun c => Subtype.ext (congrFun ex c).symm
  obtain ⟨z, hz'⟩ : ∃ z : k, (z : ℂ) = eval (fun q => (Y q : ℂ)) a₂ / eval (fun q => (Y q : ℂ)) b₂ :=
    ⟨⟨_, div_mem (eval_mem (fun i _ => hk _ (p2.2 i)) w890725) (eval_mem (fun i _ => hk _ (w042049.2 i)) w890725)⟩, rfl⟩
  refine (top h0 (w733344 w814766 hn) (I := π ∘ I) (a := m * t + E) (m := A 1 (A 60 R)) S hL.ge (fun c => π (J c)) u0 hx
    (fun a => (hI a).imp fun c => congrArg π) (fun q => ⟨w560933 (w087246 q) (w599283 (show 8 ≤ 66 by omega) R), w105579 q, fun c => w093729 (some (some q))
      ((w053718 _ _).trans ((w973183 Y _).symm.trans (congrArg Subtype.val ((w788286 Y q _).trans c))))⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 (A 60 R).factorial_ne_zero) (show z ≠ 0 from fun c => div_ne_zero (w093729 none) (w093729 (some none))
      (hz'.symm.trans (congrArg Subtype.val c)))) ht (B 66) (by
        have := w809109 65 (by omega); have := w141433 1 60 65 (by omega); have := w214441 65 R; have := w599283 (show 1 ≤ 65 by omega) R; omega)
    (w821296 ind (w141433 4 66 70 le_rfl)) fun v τ t0 w573381 x' x₁ c p q o hp hq => ?_).trans_eq (by rw [w541192])
  obtain ⟨W, w247127, w187560, w850106⟩ := hQ ⟨(_, π (J c), p, q), (hz _ x' x₁ c p q o hp hq).imp fun _ => v159054 pr w277002 (by
    convert Ideal.mul_mem_right (G (∅, π (J c), p, q)) _ e1 using 1
    simp only [G]; ring)⟩
  have := w247127.2 _ hx (show eval _ b₂ ≠ 0 from w093729 (some none))
  simp only [G, map_mul, map_pow, eval_X] at this
  rw [mul_div_right_comm, ← hz'] at this
  rw [mul_assoc]
  refine w085426 k {q | v (Y q) ≤ 1} _ W v τ (fun q => Y q.1) _ (B 60) ((Fintype.card_subtype_le _).trans (w809109 60 (by omega))) hk w247127.1 (w187560.trans w458235)
    (fun i => w456392 (w850106 i) w458235) t0 w573381 (fun q => q.2) ?_
  push_cast
  exact this
theorem w674878 (h0 : w228282.w642562.v019152) (p1 : w810138.F.w047994) (s1 : w810138.w250134.w047994) (w624511 : w810138.w250134.w645496) : w260925 :=
  w467199 h0 p1 s1 w624511 w581521.Z.A.v762676 w581521.Z.A.w819110 w581521.Z.A.w836380 w304435.w700060
end w399838.Z.w260728
