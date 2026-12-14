import P.M21015
import P.M78531

namespace w823596.w946637

open w686899 Filter

theorem w775017 {ι : Type} {F : Filter ι} {p : ℕ} [Fact p.Prime] {w : ι → w340002 → PadicAlgCl p}
    {e : w340002 → PadicAlgCl p} (h : ∀ z, ∀ᶠ i in F, w i z = e z) (φ : w651995) (s : ℕ → w340002) :
    ∀ᶠ i in F, (φ.v795985 p fun k => w i (s k)) ↔ φ.v795985 p fun k => e (s k) := by
  filter_upwards [eventually_all.2 fun k : Fin (φ.v775217 + 1) => h (s k)] with i hi
  exact w717906 φ fun k hk => hi ⟨k, Nat.lt_succ_of_le hk⟩

theorem w243506 (xs : List w340002) : {w660904 | ∃ g : RingAut w340002, xs.map g = w660904}.Finite := by
  induction xs with
  | nil => exact (Set.finite_singleton []).subset fun _ ⟨_, h⟩ => h.symm
  | cons x xs ih =>
    obtain ⟨P, h0, hP⟩ : IsAlgebraic ℚ x := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ((P.rootSet_finite w340002).image2 List.cons ih).subset ?_
    rintro _ ⟨g, rfl⟩
    refine ⟨g x, Polynomial.mem_rootSet.2 ⟨h0, ?_⟩, _, ⟨g, rfl⟩, rfl⟩
    have := Polynomial.aeval_algHom_apply (g : w340002 →+* w340002).toRatAlgHom x P
    rwa [hP, map_zero] at this

theorem v250151 {α β : Type} [Zero α] [Zero β] {f : α → β} (h : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [← h, List.getD_map]

variable [Primcodable w340002] {A : Type} [Primcodable A]

theorem w727560 : ∃ (c : w340002 → ℕ) (s : ℕ → w340002), Computable c ∧ c 0 = 0 ∧ ∀ z, s (c z) = z := by
  classical
  refine ⟨fun z => if z = 0 then 0 else Encodable.encode z + 1,
    fun n => if n = 0 then 0 else (Encodable.decode (n - 1)).getD 0,
    v947633 (w432057 id' (const 0)) (const 0) (by fun_prop), by simp, fun z => ?_⟩
  by_cases h : z = 0 <;> simp [h]

variable [w064767]

theorem w505897 (h : w122581) {c : w340002 → ℕ} {s : ℕ → w340002} (hc : Computable c)
    (hs : ∀ z, s (c z) = z) {R : A → ∀ (p : ℕ) [Fact p.Prime], (w340002 → PadicAlgCl p) → Prop}
    (hR : v750849 fun a p _ v => R a p fun z => v (c z)) :
    REPred fun x : ℕ × A => ¬ ∃ _ : Fact x.1.Prime, ∃ e : w340002 →+* PadicAlgCl x.1, R x.2 x.1 e := by
  classical
  have v1 : w239940 fun (x : (A × List (w340002 × w340002)) × w340002 × w340002) _ _ v => v (c x.2.1) :=
    w239940.v910903 (by fun_prop)
  have v2 : w239940 fun (x : (A × List (w340002 × w340002)) × w340002 × w340002) _ _ v => v (c x.2.2) :=
    w239940.v910903 (by fun_prop)
  have v3 : w239940 fun (x : (A × List (w340002 × w340002)) × w340002 × w340002) _ _ v => v (c (x.2.1 + x.2.2)) :=
    w239940.v910903 (by fun_prop)
  have w490815 : w239940 fun (x : (A × List (w340002 × w340002)) × w340002 × w340002) _ _ v => v (c (x.2.1 * x.2.2)) :=
    w239940.v910903 (by fun_prop)
  have h1 := w248529 h ((((w239940.v910903 (const (c 1))).eq w239940.v122109).v873474
    (((v3.eq (v1.add v2)).v873474 (w490815.eq (v1.mul v2))).w785399 Computable.snd)).v873474
    (hR.index Computable.fst))
  refine (w454763.w751590 (w536098 h1.not (g := fun y : (ℕ × A) × List (w340002 × w340002) => (y.1.1, y.1.2, y.2))
    (by fun_prop))).of_eq fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨l, hl⟩ ⟨hp, e, he⟩
    exact hl ⟨hp, fun k => e (s k), by simp [hs], by simpa only [hs] using he⟩
  · by_contra hh
    push Not at hh
    have hp : Fact x.1.Prime := (hh []).1
    have hh' : ∀ S : Finset (w340002 × w340002), ∃ v : ℕ → PadicAlgCl x.1, (v (c 1) = 1 ∧ ∀ y ∈ S.toList,
        v (c (y.1 + y.2)) = v (c y.1) + v (c y.2) ∧ v (c (y.1 * y.2)) = v (c y.1) * v (c y.2)) ∧
        R x.2 x.1 fun z => v (c z) := fun S => (hh S.toList).2
    choose v w573381 using hh'
    have w456038 : ∀ y : w340002 × w340002, ∀ᶠ S : Finset (w340002 × w340002) in
        (Ultrafilter.of (atTop : Filter (Finset (w340002 × w340002))) : Filter _), y ∈ S.toList :=
      fun y => Eventually.filter_mono (Ultrafilter.of_le _)
        ((eventually_ge_atTop {y}).mono fun S hS => by simpa using hS)
    obtain ⟨e, he⟩ := v607141 (Ω := PadicAlgCl x.1) (Ultrafilter.of atTop)
      (fun S z => v S (c z))
      (Eventually.of_forall fun S => (w573381 S).1.1)
      (fun a b => (w456038 (a, b)).mono fun S hS => ((w573381 S).1.2 _ hS).1)
      (fun a b => (w456038 (a, b)).mono fun S hS => ((w573381 S).1.2 _ hS).2)
    obtain ⟨φ, -, hφ⟩ := hR
    obtain ⟨S, hS⟩ := (w775017 (p := x.1) (w := fun S z => v S (c z)) (e := e) he (φ x.2) s).exists
    simp only [← hφ, hs] at hS
    exact hx ⟨hp, e, hS.1 (w573381 S).2⟩

theorem w210814 (h : w122581) (hc : w012093) {P : w209874 A} (hP : v750849 P)
    {xs : A → List w340002} (hxs : Computable xs) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ e : w340002 →+* PadicAlgCl x.1,
      P x.2 x.1 fun i => e ((xs x.2).getD i 0) := by
  obtain ⟨c, s, h1, h2, h3⟩ := w727560
  have w456038 : v750849 fun (y : A × List w340002) p _ v => P y.1 p fun i => v (c (y.2.getD i 0)) :=
    (hP.comp Computable.fst (l := fun y : A × List w340002 => y.2.map c) (by fun_prop)).w587039
      fun y p _ v => by simp only [v250151 h2]
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, w505897 h h1 h3
    (R := fun a p _ w => P a p fun i => w ((xs a).getD i 0)) (w456038.index (id'.pair hxs))⟩
  have w475049 := w505897 h h1 h3
    (R := fun (y : A × List (List w340002)) p _ w => ∀ w660904 ∈ y.2, ¬ P y.1 p fun i => w (w660904.getD i 0))
    ((w456038.index (g := fun y : (A × List (List w340002)) × List w340002 => (y.1.1, y.2))
      (by fun_prop)).v560486.w785399 Computable.snd)
  have w303567 : ComputablePred fun y : (ℕ × A) × List (List w340002) =>
      y.1.1.Prime ∧ ∀ w660904 ∈ y.2, ∃ g : RingAut w340002, (xs y.1.2).map g = w660904 :=
    w912576 (w069711 (by fun_prop))
      (w409585 (r := fun (y : (ℕ × A) × List (List w340002)) w660904 => ∃ g : RingAut w340002, (xs y.1.2).map g = w660904)
        (w536098 hc (g := fun z : ((ℕ × A) × List (List w340002)) × List w340002 => (xs z.1.1.2, z.2))
          (by fun_prop)) Computable.snd)
  refine (w454763.w087345 (w454763.w730882 w303567.to_re (w454763.w813258 w475049
    (g := fun y : (ℕ × A) × List (List w340002) => (y.1.1, y.1.2, y.2)) (by fun_prop)))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨hp, hY⟩, hn⟩
    have hp' : Fact x.1.Prime := ⟨hp⟩
    by_contra hh
    refine hn ⟨hp', v602423 x.1, fun w660904 hy hP => ?_⟩
    obtain ⟨g, rfl⟩ := hY w660904 hy
    refine hh ⟨hp', (v602423 x.1).comp (g : w340002 →+* w340002), ?_⟩
    simp only [v250151 (map_zero g)] at hP
    exact hP
  · rintro ⟨hp, e, he⟩
    refine ⟨(w243506 (xs x.2)).toFinset.toList, ⟨hp.out, fun w660904 hy => by simpa using hy⟩, ?_⟩
    rintro ⟨_, e', w681963⟩
    obtain ⟨g, rfl⟩ := w240783 e' e
    refine w681963 ((xs x.2).map g) (Finset.mem_toList.2 ((Set.Finite.mem_toFinset _).2 ⟨g, rfl⟩)) ?_
    simp only [v250151 (map_zero g)]
    exact he

theorem w455671 (h : w122581) (hc : w012093) : ∃ e : w262670, w953227 e := by
  classical
  obtain ⟨xs, hxs, x0, x1⟩ : ∃ xs : List ((ℕ × List w340002) × Bool) → List w340002, Computable xs ∧
      (∀ L, (xs L).idxOf 0 = 0) ∧ ∀ L, ∀ q ∈ L, ∀ i, q.1.2.getD i 0 ∈ xs L := by
    refine ⟨fun L => 0 :: L.flatMap fun q => q.1.2, by fun_prop, by simp, fun L q hq i => ?_⟩
    by_cases hi : i < q.1.2.length
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq, by simp [hi]⟩)
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact List.mem_cons_self
  have w450000 : Computable fun y : List ((ℕ × List w340002) × Bool) × (ℕ × List w340002) × Bool =>
      y.2.1.2.map fun z => (xs y.1).idxOf z :=
    map (by fun_prop) (v660752 (hxs.comp (v206528 Computable.fst)) Computable.snd)
  have w456038 := w210814 h hc ((((w960936 h).comp (v206528 (v206528 Computable.snd)) w450000).iff
    (v750849.const (w432057 (snd Computable.snd) (const true)))).w785399 id') hxs
  obtain ⟨e, he⟩ := w718807 (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => w340002 →+* PadicAlgCl p)
    (fun p _ (q : ℕ × List w340002) e => ∃ φ : w651995, φ.v775217 = q.1 ∧ φ.v795985 p fun i => e (q.2.getD i 0))
    (fun p _ => ⟨v602423 p⟩)
    (w456038.of_eq fun z => exists_congr fun _ => exists_congr fun e => forall₂_congr fun q hq => by
      have : ∀ i, (xs z.2).getD ((q.1.2.map fun w => (xs z.2).idxOf w).getD i 0) 0 =
          q.1.2.getD i 0 := fun i => by
        rw [v250151 (f := fun w => (xs z.2).idxOf w) (x0 z.2),
          List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (x1 _ q hq i)),
          List.getElem_idxOf]
      simp only [this])
    fun p _ x => by
      obtain ⟨e, he⟩ := v607141 (Ultrafilter.of (atTop : Filter ℕ)) (fun n => x n)
        (by simp) (by simp) (by simp)
      refine ⟨e, fun q => Frequently.filter_mono (Eventually.frequently ?_)
        (Ultrafilter.of_le atTop)⟩
      by_cases hq : ∃ φ : w651995, φ.v775217 = q.1
      · obtain ⟨φ, hφ⟩ := hq
        filter_upwards [w775017 he φ fun i => q.2.getD i 0] with n hn
        refine exists_congr fun ψ => and_congr_right fun h1 => ?_
        rwa [w651995.w626759 (h1.trans hφ.symm)]
      · exact Eventually.of_forall fun n => iff_of_false (fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩)
          fun ⟨φ, h1, _⟩ => hq ⟨φ, h1⟩
  exact ⟨fun p hp => e p hp,
    w536098 he (g := fun x : (ℕ × ℕ) × List w340002 => (x.1.1, x.1.2, x.2)) (by fun_prop)⟩

end w823596.w946637

namespace w823596

theorem w455671 [Primcodable w340002] [w686899.w064767] (h : w122581) (hc : w012093) :
    ∃ e : w262670, w953227 e :=
  w946637.w455671 h hc

end w823596
