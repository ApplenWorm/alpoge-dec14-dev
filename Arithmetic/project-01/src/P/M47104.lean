import P.M97169
import P.M41485

namespace w595962

open v587365 w807688 NumberField IntermediateField w217432.w711555

theorem w926949.v896824 {K : w870640} {A B : w589644 K} (h : w926949 A B) : dim A = dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

noncomputable def equations (g : ℕ) (x : v107705) : w965667 :=
  (x.2.2.2.1, x.2.2.2.2.map (w982453 (w100696 g (16 * x.1.1)) x.1.2))

def w766903 (g q d : ℕ) : ℕ := 9 * (q * q * (w289046 g q d).factorial)

variable [Primcodable w340002]

private theorem w822113 (field : w196296) {D H : ℕ → ℕ → ℕ} {q : ℕ → ℕ}
    (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) :
    ∃ R : ((w340002 × w340002) × ℕ) × ℕ → List w965667, Computable R ∧ ∀ α δ n g, ∃ (ζ : w340002) (k : ℕ) (L : List v107705),
      k = w766903 g (q n) (D n (q n)) ∧ IsPrimitiveRoot ζ (2 * w019135 g k ^ 2) ∧
      R (((α, δ), n), g) = (v879284 (fun x y => open Classical in decide ((v338238 g x).w403563
        (v338238 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L).map (equations g) ∧
      (∀ x ∈ L, v413125 α δ ζ n g k (q n) (w289046 g (q n) (D n (q n))) x) ∧
      ∀ m (c : w838412 g k m), c.v225906 ℚ⟮α⟯ n → c.w085875 ℚ⟮α⟯ (2 * δ) → c.w367364 ℚ⟮α⟯ (3 * δ) →
        c.w514595 ζ (q n) (w289046 g (q n) (D n (q n))) → c.v721114 (H n k) →
          ∃ y, ((k, m), y) ∈ L ∧ v338238 g ((k, m), y) = c := by
  classical
  have : w823596.w686899.w064767 := ⟨field.1, field.2⟩
  obtain ⟨L, hL, l⟩ := w262025 field (w489642 field)
  obtain ⟨Z, w512847, z⟩ := v991206 field
  have n : Computable fun x : ((w340002 × w340002) × ℕ) × ℕ => x.1.2 := w823596.w686899.snd .fst
  have q' := hq.comp n
  have d := hD.comp n q'
  have r : Computable fun x : ((w340002 × w340002) × ℕ) × ℕ => w289046 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    w823596.w686899.add (w823596.w686899.add (w823596.w686899.add (w823596.w686899.mul (w691891 .snd q') d) (w823596.w686899.mul (.const 8) d))
      (w823596.w686899.mul d d)) (.const 1)
  have k : Computable fun x : ((w340002 × w340002) × ℕ) × ℕ => w766903 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    w823596.w686899.mul (.const 9) (w823596.w686899.mul (w823596.w686899.mul q' q') (w823596.w686899.v038148 r))
  have ζ := w512847.comp (w823596.w686899.mul (.const 2) (w823596.w686899.pow (w486935 .snd k) (.const 2)))
  have c := hL.comp ((Computable.fst.pair (Computable.snd.pair (hH.comp n k))).pair (k.pair (ζ.pair (q'.pair r))))
  have T := (w823596.w686899.w536098 w870327 (g := fun x : (((w340002 × w340002) × ℕ) × ℕ) × v107705 × v107705 =>
    (((x.1.1.1.1, q x.1.1.2, D x.1.1.2 (q x.1.1.2)), x.1.2), x.2)) ((((w823596.w686899.v206528 (w823596.w686899.v206528 (w823596.w686899.v206528 .fst))).pair
      ((q'.comp .fst).pair (d.comp .fst))).pair (w823596.w686899.snd .fst)).pair .snd)).decide
  have x : Computable fun x : (((w340002 × w340002) × ℕ) × ℕ) × v107705 => x.2.2.2.2 := w823596.w686899.snd (w823596.w686899.snd (w823596.w686899.snd .snd))
  have e : Computable fun x : (((w340002 × w340002) × ℕ) × ℕ) × v107705 => equations x.1.2 x.2 := (w823596.w686899.v206528 x).pair
    (w994840 (w691891 (w823596.w686899.snd .fst) (w823596.w686899.v206528 (w823596.w686899.v206528 .snd))) (w823596.w686899.snd (w823596.w686899.v206528 .snd))
      (w823596.w686899.snd x))
  refine ⟨_, w727730 (w208881 (T := fun (a : ((w340002 × w340002) × ℕ) × ℕ) x y => decide ((v338238 a.2 x).w403563
    (v338238 a.2 ((x.1.1, y.1.2), y.2)) ℚ⟮a.1.1.1⟯ (q a.1.2) (D a.1.2 (q a.1.2)))) T c) e, fun α δ n g =>
      ⟨_, _, _, rfl, z _ ?_, rfl, l _ _ _ _ _ _ _ _ _⟩⟩
  have := q₀ n
  unfold w019135 w100696 w766903
  positivity

theorem w493371 (field : w196296) {β : ℕ → ℕ} {D H : ℕ → ℕ → ℕ}
    {q : ℕ → ℕ} (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) (covers : v665085 β)
    (sound : w710810) (complete : w073910 β D) (w253013 : w591331 β q H) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → w937766 R b := by
  classical
  obtain ⟨R, hR, w721853⟩ := w822113 field hD hH hq q₀
  obtain ⟨N, hN, level⟩ := w247468 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g), w823596.w686899.v622743
    (w823596.w686899.v377363 (w823596.w686899.add .snd (.const 1))) (h := fun (x : (w340002 × w340002) × ℕ) g => R ((x.1, N x), g))
    (hR.comp (((w823596.w686899.v206528 .fst).pair (hN.comp .fst)).pair .snd)), fun b hb => ?_⟩
  have key (α δ : w340002) [NumberField ℚ⟮α⟯] (deg : Module.finrank ℚ ℚ⟮α⟯ ≤ b) (m : δ ∈ ℚ⟮α⟯) (o : δ ≠ 0)
      (i : IsIntegral ℤ δ) (g : ℕ) (hg : g ≤ b) :
      (∀ x ∈ R (((α, δ), N ((α, δ), b)), g), ∃ A : w589644 ℚ⟮α⟯, dim A = g ∧ w085875 b δ A ∧ w807485 x A) ∧
      (∀ A : w589644 ℚ⟮α⟯, dim A = g → w085875 b δ A → ∃ x ∈ R (((α, δ), N ((α, δ), b)), g), w807485 x A) ∧
      (R (((α, δ), N ((α, δ), b)), g)).Pairwise fun x y =>
        ∀ A B : w589644 ℚ⟮α⟯, w807485 x A → w807485 y B → ¬ w926949 A B := by
    obtain ⟨h₂, h₃, w739387, w641148⟩ := level α δ b
    replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
    obtain ⟨ζ, k, L, hk, root, e, pass, w634149⟩ := w721853 α δ (N ((α, δ), b)) g
    generalize N ((α, δ), b) = n at *
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : w340002) = δ :=
      ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
    have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : w340002) = 2 * ((x : ℚ⟮α⟯) : w340002) := rfl
    have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : w340002) = 3 * ((x : ℚ⟮α⟯) : w340002) := rfl
    have nine : 9 ∣ k := hk ▸ dvd_mul_right _ _
    have above {A : w589644 ℚ⟮α⟯} (good : w085875 b ((x : ℚ⟮α⟯) : w340002) A) : w205631 (β n) n A :=
      ⟨good.1.trans (hb _ h₃), fun w E l => ((w253231 x).1 good.2).1 w E
        (le_antisymm (w265827 (E.e.comp (algebraMap ℚ⟮α⟯ w340002)) (2 * x)) (two ▸ w641148 _ E.e o l))⟩
    have w023062 (y) (hy : y ∈ L) : ∃ A : w589644 ℚ⟮α⟯, dim A = g ∧ w085875 b ((x : ℚ⟮α⟯) : w340002) A ∧
        (v338238 g y).w012522 A ∧ w807485 (equations g y) A := by
      have p := pass y hy
      obtain ⟨A, dim, w561058, -⟩ := p.valid.w539331
      exact ⟨A, dim, ⟨dim.trans_le hg, (w253231 x).2 ⟨(p.valid.w921658 w561058 x).1 (two ▸ p.two),
        (p.valid.w644295 (p.exponent ▸ nine) (p.valid.w888338 covers h₂ deg w739387 (hg.trans (hb _ h₃)))
          w561058 x).1 (three ▸ p.three)⟩⟩, w561058, w634773 p.length p.valid A w561058⟩
    obtain ⟨sub, pair, cover⟩ := w041444 (fun x y => open Classical in decide ((v338238 g x).w403563
      (v338238 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L
    rw [e]
    refine ⟨List.forall_mem_map.2 fun y hy => (w023062 y (sub.subset hy)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
      ?_, List.pairwise_map.2 (pair.imp_of_mem ?_)⟩
    · rintro A rfl good
      obtain ⟨p, p'⟩ := (w253231 x).1 good.2
      obtain ⟨m, c, valid, small, w561058, f⟩ := w253013 _ n A k _ ζ h₂ deg w739387 (above good)
        (by have := q₀ n; rw [hk, w766903]; positivity) (Dvd.intro_left 9 hk.symm) root
      obtain ⟨y, hy, rfl⟩ := w634149 m c valid (two ▸ (valid.w921658 w561058 x).2 p) (three ▸
        (valid.w644295 nine (valid.w888338 covers h₂ deg w739387 (hg.trans (hb _ h₃))) w561058 x).2 p') f small
      obtain h | ⟨⟨⟨k', m'⟩, z⟩, hz, h⟩ := cover _ hy
      · exact ⟨_, List.mem_map_of_mem h, w634773 (pass _ hy).length valid A w561058⟩
      · obtain ⟨B, -, -, d, p⟩ := w023062 _ (sub.subset hz)
        have u := pass _ (sub.subset hz)
        obtain rfl : k' = k := u.exponent
        exact ⟨_, List.mem_map_of_mem hz, p.w206666
          (sound _ n n _ _ _ _ _ _ ζ _ _ A B valid u.valid f u.w253013 w561058 d (by simpa using h))⟩
    · rintro ⟨⟨k₁, m₁⟩, y⟩ ⟨⟨k₂, m₂⟩, z⟩ hy hz h A B p p' j
      obtain ⟨A', -, good, d, r⟩ := w023062 _ (sub.subset hy)
      obtain ⟨B', -, -, d', r'⟩ := w023062 _ (sub.subset hz)
      have u := pass _ (sub.subset hy)
      have v := pass _ (sub.subset hz)
      obtain rfl : k₁ = k := u.exponent
      obtain rfl : k₂ = k₁ := v.exponent
      exact (show ¬ _ by simpa using h) (complete _ n n n _ _ _ _ _ _ ζ _ _ A' B' deg w739387 (hg.trans (hb _ h₃)) (above good)
        u.valid v.valid u.w253013 v.w253013 d d' (((p'.w206666 j).w206666 (r.w563291 p)).w563291 r'))
  refine ⟨fun α δ _ deg m o i => ⟨fun x hx => ?_, fun A good => ?_⟩, fun α δ _ deg m o i =>
    List.pairwise_flatMap.2 ⟨fun g hg => (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).2.2,
      List.pairwise_lt_range.imp_of_mem fun {g g'} hg hg' l x hx y hy A B p p' j => l.ne ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    exact ((key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx).imp fun _ h => h.2
  · obtain ⟨x, hx, p⟩ := (key α δ deg m o i _ good.1).2.1 A rfl good
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, p⟩
  · obtain ⟨A', rfl, -, r⟩ := (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx
    obtain ⟨B', rfl, -, r'⟩ := (key α δ deg m o i g' (Nat.lt_succ_iff.1 (List.mem_range.1 hg'))).1 y hy
    exact (r.w563291 p).v896824.trans (j.v896824.trans (p'.w563291 r').v896824)

end w595962
