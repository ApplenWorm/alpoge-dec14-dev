import P.M19524

noncomputable section

namespace w439130.w618655.w307631

open w893729 w893729.v999155 w532383
open w893729.v425721 (w085440 v887172 w955998)

variable {P : Type} [v074912 P] {V : P → Type} (al : w983855) (w097175 : w080159) (tr : w690320) (mm : w450891)
  {S : P → v088177}

theorem w046968 (T : v088177) :
    sz T = T.g + T.n₀ + T.n₁ + T.A + T.m + T.s + T.r + T.M + T.M' + T.M₁ + T.L + T.L' + T.L₁ := rfl

section

variable (hS : w733139 S)
include hS

theorem v075571 : w733139 fun π => (S π).g := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w470973 : w733139 fun π => (S π).n₀ := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w485242 : w733139 fun π => (S π).n₁ := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w563421 : w733139 fun π => (S π).A := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem v401834 : w733139 fun π => (S π).m := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w684822 : w733139 fun π => (S π).s := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w069996 : w733139 fun π => (S π).r := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w412504 : w733139 fun π => (S π).M := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w631380 : w733139 fun π => (S π).M' := hS.w614719 fun π => by rw [w046968, w214079]; omega
theorem w940352 : w733139 fun π => (S π).M₁ := hS.w614719 fun π => by rw [w046968, w214079]; omega

theorem w221223 {w : P → ℕ} (hw : w733139 w) : w733139 fun π => dim (S π).g (w π) := ((w733139.const 2).mul hw).v121055.mul (v075571 hS).v121055
theorem w992997 : w733139 fun π => 2 * (S π).n₀ + (S π).n₁ - 1 := (((w733139.const 2).mul (w470973 hS)).add (w485242 hS)).v121055
theorem w764756 : w733139 fun π => 2 * (S π).n₀ + (S π).n₁ + 1 :=
  (((w733139.const 2).mul (w470973 hS)).add (w485242 hS)).add (.const 1)

theorem w813990 : w133511 fun π => w941028 (S π) :=
  ((w133511.fin (w221223 hS (w470973 hS))).v227210 ((w133511.fin (w221223 hS (w470973 hS))).v227210 (w133511.fin (w221223 hS (w485242 hS))))).v078602
    (((w133511.fin (w221223 hS (.const 2))).v227210 (w133511.fin (w221223 hS (w992997 hS)))).v078602 (w133511.fin (w221223 hS (w764756 hS))))

theorem w397446 : w133511 fun π => w860363 (S π) :=
  (w133511.fin (w221223 hS (.const 2))).v078602 ((w133511.fin (w221223 hS (w992997 hS))).v227210
    (((w133511.fin (w221223 hS (w764756 hS))).v078046 (w813990 hS)).v227210 (w133511.fin (w221223 hS (w764756 hS)))))

end

variable (z : ∀ π, v476208 (V π) (S π)) (ν : P → ℕ)

include al

theorem w962190 (i : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) (t : ∀ π, w941028 (S π)) :
    w851393 V fun π τ => ((z π).map τ.φ).w083519 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).w083519 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ _ t =>
    al.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).w083519 (ν (ρ π)) (i (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ t => ?_) fun _ _ ρ' _ t => ?_
  all_goals simp only [v476208.w083519, v476208.map, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.map_apply]
  · exact al.mul (al.sub (al.mul (al.atom _) (al.atom _)) (al.mul (al.atom _) (al.atom _))) (al.atom _)
  · exact w377362 al _ (al.mul (al.atom _) (al.atom _)) al.zero
  · exact al.mul (al.atom _) (al.atom _)

theorem w018608 (hS : w733139 S) (i : ∀ π, Fin (dim (S π).g 2)) (t : ∀ π, w860363 (S π)) :
    w851393 V fun π τ => ((z π).map τ.φ).w722740 (ν π) (i π) (t π) := by
  refine al.elim (f := fun π τ t => ((z π).map τ.φ).w722740 (ν π) (i π) t) t (fun _ _ ρ _ t => ?_) fun _ _ ρ hρ t => ?_
  all_goals simp only [v476208.w722740, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
  · exact w377362 al _ al.one al.zero
  · exact al.det ((w221223 hS (w764756 hS)).comp hρ) fun _ _ ρ' _ j => w428563 al
      (fun π τ => (((z (ρ (ρ' π))).map τ.φ).w083519 (ν (ρ (ρ' π)))).submatrix id (t (ρ' π)).2.1) _ _ _ _
      (w962190 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (t (ρ' π)).2.1 (j π).2)
      (al.mul (al.atom fun π => (z (ρ (ρ' π))).A (i (ρ (ρ' π))) ((S (ρ (ρ' π))).σ (j π).1))
        (al.atom fun π => (z (ρ (ρ' π))).D (t (ρ' π)).1 ((S (ρ (ρ' π))).σ (j π).1)))

theorem w268621 (hS : w733139 S) (t : ∀ π, w941028 (S π)) (j : ∀ π, Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1))) :
    w851393 V fun π τ => ((z π).map τ.φ).v724479 (ν π) (t π) (j π) := by
  simp only [v476208.v724479]
  exact al.div (al.det (w221223 hS (w764756 hS)) fun _ _ ρ _ l => w830421 al
      (fun π τ => ((z (ρ π)).map τ.φ).E.submatrix id (S (ρ π)).σ) _ _ _ _
      (al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))
      (w962190 al (fun π => z (ρ π)) (fun π => ν (ρ π)) (fun π => (l π).2) fun π => t (ρ π)))
    (al.det (w221223 hS (w764756 hS)) fun _ _ ρ _ l => al.atom fun π => (z (ρ π)).E (l π).1 ((S (ρ π)).σ (l π).2))

include w097175

theorem w036592 (m : P → ℕ → ℕ) (j : P → ℕ) (hm : w733139 fun π => m π (j π)) (t : ∀ π, w941028 (S π)) :
    v174850 V fun π τ => ((z π).map τ.φ).w654594 τ.v (m π) (j π) (t π) :=
  w097175.elim (f := fun π τ t => ((z π).map τ.φ).w654594 τ.v (m π) (j π) t) t
    (fun _ _ ρ hρ _ => w097175.inv (w097175.pow (w097175.atom (al.atom fun π => (z (ρ π)).q)) (hm.comp hρ))) fun _ _ ρ _ t =>
    w097175.elim (f := fun π τ t => ((z (ρ π)).map τ.φ).w654594 τ.v (m (ρ π)) (j (ρ π)) (.inr t)) t
      (fun _ _ ρ' _ _ => w097175.inv (w097175.atom (al.atom fun π => (z (ρ (ρ' π))).q))) fun _ _ _ _ _ => w097175.zero

include tr in
theorem w501014 (hS : w733139 S) (m : P → ℕ → ℕ) {c : P → ℕ} (hc : w733139 c) (hm : ∀ π j, m π j ≤ c π) :
    w540363 V fun π τ => ((z π).map τ.φ).w717044 τ.v (ν π) (m π) :=
  tr.log (w097175.max w097175.one (w097175.many
    (I := fun π => w941028 (S π) × {j : Fin (dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1)) // j.1 < ν π})
    (f := fun π τ x => τ.v (((z π).map τ.φ).v724479 (ν π) x.1 x.2) * ((z π).map τ.φ).w654594 τ.v (m π) x.2.1 x.1)
    ((w813990 hS).v227210 ((w133511.fin (w221223 hS (w764756 hS))).v377830 _)) fun _ _ ρ hρ x => w097175.mul
      (w097175.atom (w268621 al (fun π => z (ρ π)) (fun π => ν (ρ π)) (hS.comp hρ) (fun π => (x π).1) fun π => (x π).2))
      (w036592 al w097175 (fun π => z (ρ π)) (fun π => m (ρ π)) (fun π => (x π).2.1)
        ((hc.comp hρ).v558824 fun _ => hm _ _) fun π => (x π).1)).1)

include mm

theorem w218701 (hS : w733139 S) (t : ∀ π, w860363 (S π)) : v174850 V fun π τ => ((z π).map τ.φ).w676237 τ.v (ν π) (t π) :=
  w097175.elim (f := fun π τ t => ((z π).map τ.φ).w676237 τ.v (ν π) t) t (fun _ _ _ _ _ => w097175.one) fun _ _ ρ hρ _ =>
    w097175.inv (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).w083519 (ν (ρ π))) (fun _ _ => 1)
      ((w221223 hS (w764756 hS)).comp hρ) (w813990 (hS.comp hρ)) (fun _ _ ρ' _ j =>
        w962190 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (fun π => (j π).1) fun π => (j π).2)
      fun _ _ _ _ _ => w097175.one).1

include tr

theorem w398100 (hS : w733139 S) : w540363 V fun π τ => ((z π).map τ.φ).v384309 τ.v (ν π) :=
  tr.log (w097175.max w097175.one (w097175.many (f := fun π τ a => w955998 τ.v (((z π).map τ.φ).w722740 (ν π))
    (((z π).map τ.φ).w676237 τ.v (ν π)) (((z π).map τ.φ).p a)) (w133511.fin (w069996 hS)) fun _ _ ρ hρ a =>
      (mm _ _ _ _ (fun π τ => ((z (ρ π)).map τ.φ).w722740 (ν (ρ π))) (fun π τ => ((z (ρ π)).map τ.φ).w676237 τ.v (ν (ρ π)))
        ((w221223 hS (.const 2)).comp hρ) (w397446 (hS.comp hρ))
        (fun _ _ ρ' w694965 j => w018608 al (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π))) (hS.comp (hρ.comp w694965))
          (fun π => (j π).1) fun π => (j π).2)
        fun _ _ ρ' w694965 j => w218701 al w097175 mm (fun π => z (ρ (ρ' π))) (fun π => ν (ρ (ρ' π)))
          (hS.comp (hρ.comp w694965)) j).2.2 (fun π τ => ((z (ρ π)).map τ.φ).p (a π))
        ⟨w133511.fin ((w221223 hS (.const 2)).comp hρ),
          al.atom fun p : Σ π, Fin (dim (S (ρ π)).g 2) => (z (ρ p.1)).p (a p.1) p.2⟩).1)

end w439130.w618655.w307631
