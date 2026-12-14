import P.M76249

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial w581521.L
open Lie (w059037 v298013)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : w063846}

theorem w706572 : w401679 D D 1 := fun x h h' _ c e _ => by
  rw [w501138] at c e
  rw [mul_one, one_mul] at e
  exact w304938 D.mem e ▸ one_mulVec x ▸ c
theorem w376183 (w022064 : w145554) {α β} (r : w401679 D G α) (l : w949582 G.L H.L β) (i : Function.Injective β.mulVec)
    (f : w042895 H (LinearMap.range β.mulVecLin)) : w401679 D H (β * α) := fun x h h' a c e z => by
  obtain ⟨γ, u, k⟩ := w022064 G H β l i f
  have l' : w949582 G.L H.L (v083616 β) := l.v508012 ℂ
  have v : ∀ y, γ *ᵥ v083616 β *ᵥ y = y := fun y => by rw [mulVec_mulVec, u, one_mulVec]
  rw [w728465] at a c e z
  rw [← mulVec_mulVec] at a c
  refine r x h (γ *ᵥ h') (w859012 u (l' _).symm a) (v _ ▸ w377429 k c :) ?_ fun b w => ?_
  · simpa only [← Matrix.mul_assoc, k, Matrix.mul_assoc _ γ, u, mul_one, Matrix.one_mul] using congrArg (γ * ·) e
  rw [← v b, w059037, ← w949582.w059037 k, show _ *ᵥ v083616 β *ᵥ b = 0 from z _ (by rw [← Matrix.mul_assoc, ← l', Matrix.mul_assoc, w, Matrix.mul_zero]),
    mulVec_zero]
theorem w228949 {m : ℕ} {F : Fin m → w063846} {ι π} (d : w878712 D F ι π) {x y : w295602 D.n ℂ}
    (h : ∀ j, w773707 (w059037 (F j).L ℂ) (v083616 (π j) *ᵥ x) (v083616 (π j) *ᵥ y)) : w773707 (w059037 D.L ℂ) x y := by
  have o : ∀ i j, j ≠ i → ∀ v, v083616 (π i) *ᵥ v083616 (ι j) *ᵥ v = 0 := fun i j e v => by
    rw [mulVec_mulVec, ← w728465, d.w358304 i j e, v083616, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  have : ∀ s : Finset (Fin m), w773707 (w059037 D.L ℂ) x (x + ∑ j ∈ s, v083616 (ι j) *ᵥ v083616 (π j) *ᵥ (y - x)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using .refl
    | insert i s n k =>
      have S : w943200 D.L (F i).L (v083616 (ι i)) (v083616 (π i)) := (d.w942729 i).v508012 ℂ
      obtain ⟨c, e⟩ : ∃ c, x + ∑ j ∈ s, v083616 (ι j) *ᵥ v083616 (π j) *ᵥ (y - x) = v083616 (ι i) *ᵥ v083616 (π i) *ᵥ x + c := ⟨_, (add_sub_cancel _ _).symm⟩
      have z := congrArg (v083616 (π i) *ᵥ ·) e
      beta_reduce at z
      rw [mulVec_add, mulVec_add, mulVec_sum, Finset.sum_eq_zero fun j a => o i j (ne_of_mem_of_not_mem a n) _,
        mulVec_mulVec _ (v083616 (π i)), S.one, one_mulVec, add_right_inj] at z
      rw [Finset.sum_insert n, add_left_comm, e, ← add_assoc, ← mulVec_add, ← mulVec_add, sub_add_cancel]
      exact (e ▸ k :).trans (w881288 (v083616 (ι i) *ᵥ · + c) (v083616 (ι i) *ᵥ ·) (fun _ _ => by rw [add_sub_add_right_eq_sub, mulVec_sub])
        (fun a b => by
          rw [w059037, w059037, w512220, add_mulVec, mulVec_add, mulVec_add, w605519 _ c, w567354, S.w168457.w059037]
          simp only [mulVec_mulVec _ (ad D.L ℂ c), S.w465623 c, ← z, w611040, Matrix.mul_zero, zero_mulVec, neg_zero, add_zero]) (h i))
  have e : ∑ j, v083616 (ι j) * v083616 (π j) = 1 := by
    simp only [← w728465]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans ((congrArg v083616 d.sum).trans w501138)
  simpa only [w424715 e, add_sub_cancel] using this .univ

theorem v038667 (ext : w934732) (sp : w234091.w792789) : w297445 := fun hc w524655 w939384 w641148 up _ w022064 w317477 w592866 D w109547 => by
  obtain ⟨m, F, π, a, b⟩ := Top.U.v989340 hc D
  have w597550 : ∀ {G α}, w925012 D G α 0 → Function.Injective α.mulVec := fun l => (injective_iff_map_eq_zero (mulVecLin _)).2 fun x e => by
    obtain ⟨⟨U, c, u1, w780697⟩, -⟩ := sp D
    exact c.inf_eq_bot.le ⟨(w780697 _ w109547.1.1).2.2 _ w109547 trivial, (u1 x).2 (l.ker x e)⟩
  have one : ∀ j, ∃ G α E, w925012 (F j) G α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (v930451 G E) ∧ v114827 G.L ∧ w401679 (F j) G α := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := w524655 _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    have w847787 : J ≠ 0 := fun z => (a j).2.1 (w084852 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := w653426 P x' w847787
    by_cases t : Aᵀ = A ∧ 2 ≤ r
    · obtain ⟨n, L, φ, e1, e2, w694113, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
      exact ⟨⟨n, L, _, e2⟩, _, E, w894284 hc (w185900 e1) (v890289 e1.1) x (w131990 φ ▸ e2) (w131990 φ ▸ mem_connectedComponentIn e2),
        v890289 e1.1, ⟨w988051 (D := ⟨n, L, _, e2⟩) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩, w598852 Q e2, 
        Matrix.mul_one (φ.map (Int.cast : ℤ → ℚ)) ▸ w376183
          (H := ⟨n, L, _, e2⟩) w022064 w706572 (w185900 e1) (v890289 e1.1) ⟨w231498 (w185900 e1), w694113.trans (Submodule.span_mono
            fun _ ⟨ω, v, p, q⟩ => ⟨ω, p, _, ⟨v, rfl⟩, q⟩)⟩⟩
    obtain ⟨G, α, l, i, p, q, k, z⟩ := w592866 ⟨_, _, J, x'⟩ E r A P cm w847787 ((w939384 r A _ P.w133764.1 (Set.forall_mem_range.2 y)
      ⟨_, ⟨σ, rfl⟩, s⟩).resolve_right fun h => t (h.elim (fun h => (w062166 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
        (·.elim (fun h => (w062166 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega) fun h =>
          ⟨(w062166 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩)))
    refine ⟨G, α, E, ⟨l.lie, l.w481399, fun y u => l.mem y ((connectedComponentIn_eq x).le u), fun v e y u => l.ker v e y
      ((connectedComponentIn_eq x).le u)⟩, i, p, q, fun v h h' g c e w => ?_⟩
    have l' : w949582 (F j).L G.L (v083616 α) := w949582.v508012 ℂ l.lie
    obtain ⟨β, u⟩ := w620623 i
    replace u := (w728465 _ _).symm.trans ((congrArg v083616 u).trans w501138)
    obtain rfl := sub_eq_zero.1 (z (h' - v083616 α *ᵥ h) (by rw [w550753, Matrix.sub_mul, e, l', sub_self]) fun b o => by
      rw [w059037, w550753, sub_mulVec, show _ *ᵥ b = 0 from w b o, w605519, mulVec_mulVec, o, zero_mulVec, neg_zero, sub_zero])
    exact w317477 ⟨_, _, J, x'⟩ E r A P t v h (w859012 u (l' _).symm g) (w859012 u e (w403913 c g).1) fun σ => let ⟨_, d, f⟩ := k σ
      (f v).symm.trans (.trans ⟨w163596 d (w066414 c), w163596 d c⟩ (f h))
  choose G α E' l i p s r using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := w611927 G
  obtain ⟨γ, w586492, g⟩ := d.v569708 (fun j => (a j).2.2.1) b l
  obtain ⟨F₀, ι', ρ', d'⟩ := w611927 F
  obtain ⟨γ', g1, g'⟩ := d'.v569708 (fun j => (a j).2.2.1) b fun j => w894284 (α := 1) hc (fun x => by simp) (fun _ _ => by simp)
    (mem_connectedComponentIn (F j).mem) (by simpa [w261683] using (F j).mem) (by
      rw [w261683, one_mulVec]; exact mem_connectedComponentIn (F j).mem)
  simp only [mulVec_zero, Finset.sum_const_zero, Matrix.one_mul] at g g' g1
  choose τ t using fun j => show ∃ τ : Matrix (Fin D.n) (Fin (F j).n) ℚ, π j * τ = 1 from
    let ⟨f, e⟩ := (toLin' (π j)).exists_rightInverse_of_surjective
      (Submodule.eq_top_of_finrank_eq ((a j).2.2.2.trans (Module.finrank_fin_fun ℚ).symm))
    ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
  obtain ⟨β', u', k'⟩ := w022064 D F₀ γ' g'.lie (w597550 g') ⟨w231498 g'.lie, fun v _ => w424715 d'.sum v ▸ sum_mem fun j _ =>
    Submodule.subset_span ⟨ι' j * ρ' j, fun z => by rw [Matrix.mul_assoc, (d'.w942729 j).w314679, ← Matrix.mul_assoc, ← (d'.w942729 j).w465623,
      Matrix.mul_assoc], _, ⟨τ j *ᵥ ρ' j *ᵥ v, rfl⟩, by
        rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ (ρ' j), g1, mulVec_mulVec _ (π j), t, one_mulVec]⟩⟩
  have w575353 : w401679 D G₀ γ := fun x h h' q c e z => by
    have v : ∀ y, β' *ᵥ v083616 γ' *ᵥ y = y := fun y => by rw [mulVec_mulVec, u', one_mulVec]
    refine v x ▸ v h ▸ w377429 k' (w228949 d' fun j => ?_)
    have S : w943200 G₀.L (G j).L (v083616 (ι j)) (v083616 (ρ j)) := (d.w942729 j).v508012 ℂ
    have w : v083616 (ρ j) * v083616 γ = v083616 (α j) * v083616 (π j) := by rw [← w728465, w586492, w728465]
    have w' : v083616 (α j) *ᵥ v083616 (π j) *ᵥ x = v083616 (ρ j) *ᵥ v083616 γ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, w]
    rw [mulVec_mulVec, mulVec_mulVec, ← w728465, g1]
    refine r j _ _ (v083616 (ρ j) *ᵥ h') (w' ▸ w859012 S.one (S.w465623 _) q) (w' ▸ w377429 S.w314679 c) ?_ fun b o => ?_
    · have := congrArg (v083616 (ρ j) * · * v083616 (τ j)) e
      simp only [← Matrix.mul_assoc, S.w314679 h', w] at this
      rwa [Matrix.mul_assoc _ _ (v083616 γ), w, Matrix.mul_assoc (v083616 (α j)), (show w949582 D.L (F j).L (v083616 (π j)) from w949582.v508012 ℂ (a j).2.2.1.1) h,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← w728465 (π j), t, w501138, Matrix.mul_one,
        Matrix.mul_one] at this
    rw [← one_mulVec b, ← S.one, ← mulVec_mulVec, w059037, ← S.w314679.w059037, show _ *ᵥ v083616 (ι j) *ᵥ b = 0 from z _ (by
      rw [S.inc, Matrix.mul_assoc, w, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (v083616 (α j)), o]; simp), mulVec_zero]
  classical
  obtain ⟨q, E, r1, r2, cm, sp, e⟩ := w641148 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, o, w⟩ := w718892 cm (fun j => (d.w942729 j).hom (d.w253539 j)) (fun j x => ⟨_, (d.w942729 j).v361912 x⟩) (fun x h y _ => by
    rw [w668922 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show w729349 (0 : w295602 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  have c := w882122 g x
  rw [mulVec_zero, add_zero] at c
  refine ⟨D', _, _, ⟨c.lie, fun y u => add_zero (w343542 (β * γ) *ᵥ y) ▸ c.mem y u⟩, w597550 c, ⟨y, E, o, w, q, r1, r2, fun ν n1 w570428 f f1 f2 =>
    sp ν n1 w570428 f f1 (f2.trans (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (Module.finrank_fin_fun ℚ))))⟩,
    fun v => ⟨_, mulVec_mulVec v β γ⟩, w376183 w022064 w575353 x.lie ((injective_iff_map_eq_zero β.mulVecLin).2 fun v (h : β *ᵥ v = 0) =>
      w668922 d.sum fun j => (w128633 (G j).mem (ext_iff_mulVec.2 fun z => ?_)).trans (mulVec_zero _).symm) y⟩
  have w747348 : ∀ u z, (β * ι j) *ᵥ ad (G j).L ℚ (ρ j *ᵥ u) *ᵥ z = ad D'.L ℚ (β *ᵥ u) *ᵥ (β * ι j) *ᵥ z := fun u z => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← (d.w942729 j).w465623, ← Matrix.mul_assoc, x.lie, Matrix.mul_assoc, mulVec_mulVec]
  rcases (s j).2 (LinearMap.ker (β * ι j).mulVecLin) fun u z h => (((d.w942729 j).w168457.mul x.lie).w059037 u z).trans (by
    rw [show _ *ᵥ z = 0 from h, mulVec_zero]) with n | n
  · exact (n.le ((w747348 v z).trans (by rw [h, w611040, zero_mulVec]))).trans (zero_mulVec z).symm
  refine ((a j).2.1 (w782741.w287734 (LinearMap.ker_eq_bot.2 (i j)) ((add_zero _).symm.trans ((w084852 hc (w128633 (G j).mem
    (ext_iff_mulVec.2 fun z => (w922871 (W := ⊥) (fun u _ => ?_) z w889875).trans (zero_mulVec z).symm))
      ((l j).mem _ (mem_connectedComponentIn (F j).mem))).trans (mulVec_zero _).symm)))).elim
  rw [← d.w253539, ← (d.w942729 j).v361912 u, ← w506176, ← (w656706 (d.w942729 j).w314679).w059037, x.ker _ ((mulVec_mulVec u β (ι j)).trans (n.ge trivial)) _
    (mem_connectedComponentIn G₀.mem), mulVec_zero]
  exact zero_mem _

end w581521.w975152.K
