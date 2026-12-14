module
public import P.M72248

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w421472 {α β : Type} (P : α → β → Prop) :
    ∀ l : List α, (∀ a ∈ l, ∃ b, P a b) →
      ∃ M : List β, M.length = l.length ∧ ∀ x ∈ l.zip M, P x.1 x.2
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM, hP⟩ := w421472 P l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: M, by simp [hM], ?_⟩
    intro x hx
    rw [List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hb
    · exact hP x hx

private theorem w984617 {n : ℕ}
    (w081924 : ∀ p q : w310290, (w310290.add p q).v324270 n = p.v324270 n + q.v324270 n)
    (w217862 : ∀ l : List (w310290 × w310290),
      (w310290.w004896 l).v324270 n = (l.map fun x => x.1.v324270 n * x.2.v324270 n).sum)
    (cs l₁ l₂ : List w310290) (h : cs.length = l₁.length + l₂.length) :
    (w310290.add (w310290.w004896 ((cs.take l₁.length).zip l₁))
        (w310290.w004896 ((cs.drop l₁.length).zip l₂))).v324270 n =
      (w310290.w004896 (cs.zip (l₁ ++ l₂))).v324270 n := by
  have hz :
      cs.zip (l₁ ++ l₂) = (cs.take l₁.length).zip l₁ ++ (cs.drop l₁.length).zip l₂ := by
    conv_lhs => rw [← List.take_append_drop l₁.length cs]
    exact List.zip_append (by simp [h])
  rw [w081924, w217862, w217862, w217862, hz, List.map_append, List.sum_append]

private theorem w177623 {m : ℕ} {f : MvPolynomial (Fin m) ℤ} {c : w310290}
    (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin m, t.1.getD i 0 = e i) (ok : ℕ → Bool)
    (w112801 : ∀ v ∈ f.vars, ok v = true) : w310290.w045376 m ok c = true := by
  simp only [w310290.w045376, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
  intro t ht i hi
  obtain ⟨e, he, hte⟩ := hc t ht
  by_cases h0 : e ⟨i, hi⟩ = 0
  · exact Or.inr ((hte ⟨i, hi⟩).trans h0)
  · exact Or.inl (w112801 ⟨i, hi⟩
      ((mem_vars_iff_mem_support _).2 ⟨e, he, Finsupp.mem_support_iff.2 h0⟩))

private theorem w125910 {n d : ℕ} {f : MvPolynomial (Fin (n + 1)) ℤ}
    {c : w310290} (hc : ∀ t ∈ c, ∃ e ∈ f.support, ∀ i : Fin (n + 1), t.1.getD i 0 = e i)
    (hd : f.degreeOf (Fin.last n) < d) : ∀ t ∈ c, t.1.getD n 0 < d := by
  intro t ht
  obtain ⟨e, he, hte⟩ := hc t ht
  have h := hte (Fin.last n)
  rw [Fin.val_last] at h
  rw [h]
  exact lt_of_le_of_lt (monomial_le_degreeOf _ he) hd

private theorem w631639 {n : ℕ} (s : w866350 n) (sc : w374183)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (w573381 : s.w656135 v) :
    sc.w983068 n v = true := by
  obtain ⟨hl, ho⟩ := w573381
  have w865778 : (v : ℕ) ≠ n := fun h => hl (Fin.ext (by simp [h]))
  have hvo : (v : ℕ) ∉ sc.others := by
    rw [hs]
    simp only [List.mem_map, Finset.mem_toList, not_exists, not_and]
    intro x hx hxv
    exact ho x hx (Fin.ext (by simp [hxv]))
  simp [w374183.w983068, w865778, hvo]

private theorem w106733 {n : ℕ} (s : w866350 n) (sc : w374183)
    (hs : sc.others = s.others.toList.map Fin.val) (v : Fin (n + 1)) (w573381 : s.w015783 v) :
    (sc.w983068 n v || v == n) = true := by
  by_cases w013595 : v = Fin.last n
  · subst w013595
    simp
  · rw [Bool.or_eq_true]
    exact Or.inl (w631639 s sc hs v ⟨w013595, w573381⟩)

theorem w499640 : w686693 := by
  intro w591321 w581550 w632393 n ρ w436464 hI
  obtain ⟨w195095, w895817⟩ := w581550 w591321
  obtain ⟨w081924, hsub, hmul, w462571, -, w329077, hpd, w345838, w886106, w217862, w646084, -, -, -⟩ := w591321
  rw [List.map_append] at hI
  obtain ⟨s, Δ, hF, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, ⟨q₃, w339513⟩, ⟨w979212, w074592⟩, hmem, ⟨N, hcov⟩,
      hnot⟩ :=
    w632393 n (ρ.map (w310290.v324270 n)) (w436464.map (w310290.v324270 n)) hI
  obtain ⟨w795580, hlv, hrv, hrd, w672845, w867565, w675665, w358853⟩ := hF
  choose code w981678 w941518 using w195095
  have hls : ∀ p : w310290, (w310290.w352812 n (List.ofFn s.w192970) p).v324270 n =
      w364020 s.w192970 (p.v324270 (n + 1)) := by
    intro p
    rw [w345838 n _ p (List.length_ofFn ..)]
    simp [w364020]
  have hG : (w310290.add (w310290.mul (code (n + 1) s.leading)
      (w310290.pow (w310290.v910903 n) s.degree)) (code (n + 1) s.remainder)).v324270 (n + 1) =
      s.w381559 := by
    rw [w081924, hmul, w462571, w329077 (n + 1) n n.lt_succ_self, w981678, w981678]
    rfl
  obtain ⟨E, hE⟩ : ∃ E : List w310290,
      E = w310290.add (w310290.mul (code (n + 1) s.leading)
        (w310290.pow (w310290.v910903 n) s.degree)) (code (n + 1) s.remainder) ::
        ((s.others.toList.map Fin.val).zip
          (s.others.toList.map fun x => code (n + 1) (s.w374670 x))).map
          fun x => w310290.v121055 (w310290.mul (code (n + 1) s.denominator) (w310290.v910903 x.1))
            x.2 := ⟨_, rfl⟩
  have w057408 : E.map (w310290.v324270 (n + 1)) =
      s.w381559 :: s.others.toList.map s.w470166 := by
    rw [hE, List.map_cons, hG, List.zip_map', List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply, hsub, hmul, w329077 (n + 1) x (Nat.lt_succ_of_lt x.isLt), w981678,
      w866350.w470166]
    rfl
  have w477261 : Ideal.span s.equations = Ideal.ofList (E.map (w310290.v324270 (n + 1))) := by
    rw [w057408]
    congr 1
    ext p
    simp [w866350.equations]
  have w558622 : ∀ e ∈ E, e.v324270 (n + 1) ∈ s.equations := by
    intro e he
    have h : e.v324270 (n + 1) ∈ E.map (w310290.v324270 (n + 1)) := List.mem_map_of_mem he
    rw [w057408] at h
    simpa [w866350.equations] using h
  obtain ⟨M, w138088, hM⟩ := w421472 (fun (f : w310290) (cs : List w310290) =>
      cs.length = E.length ∧
        (w310290.w004896 (cs.zip E)).v324270 (n + 1) =
          (w310290.mul (code (n + 1) Δ) f).v324270 (n + 1))
      (ρ.map (w310290.trunc n)) (by
        intro f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        refine w895817 (n + 1) E _ ?_
        rw [← w477261, hmul, w981678, w886106]
        exact hmem _ (List.mem_map_of_mem hg))
  obtain ⟨w775528, w144644, hC⟩ := w421472
      (fun (e : w310290) (cf : List w310290 × List w310290) =>
        cf.1.length = ρ.length ∧ cf.2.length = w436464.length ∧
          (w310290.mul (w310290.pow (w310290.w352812 n (List.ofFn s.w192970)
              (code (n + 1) Δ)) N)
            (w310290.pow (w310290.w352812 n (List.ofFn s.w192970) e) N)).v324270 n =
          (w310290.add (w310290.w004896 (cf.1.zip ρ))
            (w310290.w004896 (cf.2.zip w436464))).v324270 n)
      E (by
        intro e he
        obtain ⟨cs, hcs, w488723⟩ := w895817 n (ρ ++ w436464)
          ((w310290.mul (w310290.pow (w310290.w352812 n (List.ofFn s.w192970)
              (code (n + 1) Δ)) N)
            (w310290.pow (w310290.w352812 n (List.ofFn s.w192970) e) N)).v324270 n) (by
            rw [hmul, w462571, w462571, hls, hls, w981678, List.map_append]
            exact hcov _ (w558622 e he))
        rw [List.length_append] at hcs
        refine ⟨(cs.take ρ.length, cs.drop ρ.length), by simp [hcs], by simp [hcs], ?_⟩
        rw [w984617 (w081924 n) (w217862 n) cs ρ w436464 hcs, w488723])
  obtain ⟨sc, w890153⟩ : ∃ sc : w374183, sc = ⟨List.ofFn s.w192970,
      s.others.toList.map Fin.val, s.degree, code (n + 1) s.leading, code (n + 1) s.remainder,
      code (n + 1) s.denominator, s.others.toList.map fun x => code (n + 1) (s.w374670 x),
      code (n + 1) Δ, code (n + 1) s.discriminant,
      (code (n + 1) s.w435420, code (n + 1) s.w525668),
      (code (n + 1) q₁, code (n + 1) q₂, code (n + 1) q₃, code (n + 1) w979212), M, N, w775528⟩ :=
    ⟨_, rfl⟩
  have w138524 : sc.equations n = E := by
    rw [w890153, hE]
    rfl
  have w366077 : (sc.w381559 n).v324270 (n + 1) = s.w381559 := by
    rw [w890153]
    exact hG
  refine ⟨sc, ?_, ?_⟩
  swap
  · rw [w890153]
    change (w310290.w352812 n (List.ofFn s.w192970) (code (n + 1) Δ)).v324270 n ∉ _
    rw [hls, w981678, List.map_append]
    exact hnot
  rw [w890153] at w138524 w366077 ⊢
  simp only [w374183.check, w138524, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine ⟨List.length_ofFn .., List.Nodup.map Fin.val_injective (Finset.nodup_toList _), ?_,
    w795580, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [w138088, List.length_map], ?_,
    w144644, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact decide_eq_true y.isLt
  · exact w177623 (w941518 _ _) _ fun v w573381 =>
      w631639 s _ rfl v (hlv v w573381)
  · exact w177623 (w941518 _ _) _ fun v w573381 =>
      w106733 s _ rfl v (hrv v w573381)
  · rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true (w125910 (w941518 _ _) hrd t ht)
  · exact w177623 (w941518 _ _) _ fun v w573381 =>
      w631639 s _ rfl v (w672845 v w573381)
  · rw [List.all_eq_true]
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact w177623 (w941518 _ _) _ fun v w573381 =>
      w106733 s _ rfl v (w867565 x (Finset.mem_toList.1 hx) v w573381)
  · exact w177623 (w941518 _ _) _ fun v w573381 =>
      w631639 s _ rfl v (w675665 v w573381)
  · rw [w646084, w081924, hmul, hmul, hpd (n + 1) n n.lt_succ_self, w366077, w981678, w981678, w981678]
    exact w358853
  · rw [w646084, hmul, w981678, w981678, w981678]
    exact hq₁.symm
  · rw [w646084, hmul, w981678, w981678, w981678]
    exact hq₂.symm
  · rw [w646084, hmul, w981678, w981678, w981678]
    exact w339513.symm
  · rw [w646084, hmul, hmul, w462571, hpd (n + 1) n n.lt_succ_self, w366077, w981678, w981678, w981678,
      List.length_map, Finset.length_toList]
    exact w074592.symm
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2⟩ := hM x hx
    rw [Bool.and_eq_true, beq_iff_eq, w646084]
    exact ⟨h1, h2.symm⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hC x hx
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨h1, h2⟩, (w646084 _ _ _).2 h3⟩

end w439130.w611278
