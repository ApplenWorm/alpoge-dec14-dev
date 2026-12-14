import P.M37372
import P.M45829
import P.M88452

set_option autoImplicit false
noncomputable section
namespace w837530.w678882
open w581521 w175273 w175273.w892357 MvPolynomial
open w810138.F (w357546)
open w056784 (w294455 v996760)
open w399838 (A)

theorem w475768 {P κ : Type} {Y : Set P} {θ : P → κ → ℂ} {R : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : w294455 R 𝒢) :
    w810138.F.v556251 Y (w357546 θ) (v996760 Y θ 𝒢 0) := by
  refine ⟨(fun F p => aeval (Sum.elim 0 (θ p)) F) '' 𝒢, Set.forall_mem_image.2 fun F m => ?_,
    Set.ext fun p => and_congr_right' ⟨fun i _ ⟨F, m, e⟩ => (congrFun e p).symm.trans (i F m), fun i F m => i _ ⟨F, m, rfl⟩⟩⟩
  obtain ⟨k, i⟩ := (h F m).2
  rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
  refine ⟨k, _, ((show F.IsHomogeneous k from i).rename_isHomogeneous (f := Sum.elim Fin.elim0 id)).map (algebraMap ℤ ℂ), fun _ => trivial,
    funext fun p => ?_⟩
  rw [eval_map, eval₂_rename, aeval_def]
  exact congrArg (F.eval₂ _ ·) (funext (Sum.rec (·.elim0) fun _ => rfl))
theorem w977744 (a : w481439) (y : w037870) (t : w432984) (l1 : w436873) (am : w492672) (fx : w299695.w409063) (p1 : w810138.w250134.w047994) (w857491 : w399838.U.w101355) (w731930 : w329198) (lm : w995626) (w322294 : w895279)
    (w983981 : w369628) (S : w911996) (zp : w200147 S) : w602596 S := fun g r M B h => by
  obtain ⟨𝒯, w097175⟩ := h.mod
  obtain ⟨b₀, d⟩ := w866782 fx w097175 (top a t l1 h)
  have k : ∀ j, ∃ w203621 w609610, w353565 (B.X r) (w228768 (w228282.co M) ((S.C B.D).θ M)) (w060384 M ⊥) (w930344 M ⊥) j ((g + r) ^ 2 + B.E.n) w203621 w609610 ∧ ∀ R, ∃ c,
      ∀ 𝒢, w294455 R 𝒢 → w923175 (w589179.w043532 j (B.X r)) (w589179.w857491 (w228768 (w228282.co M) ((S.C B.D).θ M))) w203621 c
        (v996760 (w589179.w043532 j (B.X r)) (w589179.w857491 (w228768 (w228282.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := fun j => by
    obtain ⟨E, e, p, -⟩ := w857491 B.D j
    obtain ⟨B', rfl⟩ := am (g * j) E
    obtain ⟨M₀, m0, z⟩ := w228282.w143928.v873474 (lm (g * j)) (zp (g * j))
    have m := Nat.mul_pos h.w499190.1 m0
    have w894543 := h.w499190.2.1.mul_right M₀
    obtain ⟨h', z⟩ := z (M * M₀) m (dvd_mul_left _ _)
    replace h' := h' w894543 (r * j) B' _ _ _ ((S.C B'.D).base _ m w894543).1
    obtain ⟨c, w085098, w113447⟩ := h'.w499190.2.2.1
    obtain ⟨⟨w111452, w457948⟩, -⟩ := a.b.w409611 _ (r * j) _ c w085098 w113447
    obtain ⟨𝒟, ε, -, q⟩ := w056784.v542856.w775107 a.l.w556812 (a.b.w860498 _ _ _ c w085098 w113447) w457948
    have u : w357546 (w228768 (B := B') 𝒟.θ ((S.C B'.D).θ (M * M₀))) = w357546 (w228768 (w228282.co (M * M₀)) ((S.C B'.D).θ (M * M₀))) :=
      w228282.w018871.w122194 (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B'.D).θ (M * M₀) x.2 i.2) (q x.1 i.1)) _
    replace z : w810138.F.w485932 (B'.X (r * j)) (w357546 (w228768 𝒟.θ ((S.C B'.D).θ (M * M₀)))) (w060384 (M * M₀) ⊥) := z (r * j) ⊥ 𝒟 w894543 B'
    rw [u] at z
    obtain ⟨w825241, w524794⟩ := h'.mod
    obtain ⟨w734652, w353001⟩ := w589179.w898034 w097175 j
    obtain ⟨x1, w838305⟩ := w322294 g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h'
    refine ⟨_, _, x1, fun R => ?_⟩
    choose! ω o using fun 𝒢 (i : w294455 R 𝒢) => w174500 (w060384 := w803383 e M) fx w353001 (((w350175 fx w524794 z
      ((w731930 g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h').1 _ (w475768 i))).image (w807418 e M)).subset fun W w =>
        (w838305 _ W (w475768 i) w).imp fun _ v => ⟨v.1, v.2.symm⟩)
    obtain ⟨s, -, v⟩ := w228282.w018871.box (Fin 0 ⊕ (Fin j → w228282.w247873 g r M × Fin ((S.C B.D).r M))) R
    obtain ⟨c, l⟩ := (s.finite_toSet.finite_subsets.image ω).bddAbove
    exact ⟨c, fun 𝒢 i => w059348 (o 𝒢 i) (l ⟨𝒢, fun F m => v F ⟨(p1 _ F R _ (i F m).1).1, fun μ => by
      exact_mod_cast (p1 _ F R _ (i F m).1).2 μ⟩, rfl⟩)⟩
  choose w203621 w609610 k c k' using k
  obtain ⟨b, w747348, w583709, w462446, w810668⟩ : ∃ b, w399838.w524132 b ∧ Fintype.card (w228282.w247873 g r M × Fin ((S.C B.D).r M)) ≤ b ∧ b₀ ≤ b ∧ (g + r) ^ 2 + B.E.n ≤ b :=
    (((Filter.eventually_ge_atTop 65536).and ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _))))).exists
  obtain ⟨C, c1, c2⟩ : ∃ C : ℕ → ℕ, Monotone C ∧ ∀ R j, j ≤ R → c j R ≤ C R := ⟨_, (partialSups fun R => partialSups (c · R) R).monotone,
    fun R j l => (le_partialSups_of_le (c · R) l).trans (le_partialSups (fun R => partialSups (c · R) R) R)⟩
  have am : ∀ k, Monotone (A k) := (ack_mono_right 6).iterate
  have f1 : Monotone fun d => A 3 (C (A 3 (d + b)) + d + b) := fun x z l =>
    am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3 (Nat.add_le_add_right l b))) l) b)
  refine ⟨_, fun x z l => f1.iterate _ (Nat.add_le_add_right l b), w730706 fx _ _ _ _ 𝒯 _ b _ w097175 (top a t l1 h) w747348 w583709 (w056784.A.w992178.mono d w462446) f1
    (fun x => (w599283 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))) (w983981 _ _ _ _ 𝒯 _ _ b C w097175 (w118534 a t l1 h) (w311513 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) w747348 w583709 c1 fun R j l => ⟨w203621 j, w609610 j, ⟨(k j).sub, (k j).w361913,
        fun Y Z p w674330 w399631 T w514551 w532452 => ((k j).up Y Z p w674330 w399631 T w514551 w532452).imp fun _ v => ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 w810668) le_rfl)⟩,
          (k j).low⟩, fun 𝒢 i => w059348 (k' j R 𝒢 i) (c2 R j l)⟩)⟩
end w837530.w678882
