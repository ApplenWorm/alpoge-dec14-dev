import P.M45104
import P.M58234

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 (w569116 w371391)
open w742786 (v294300 w060579 w486150 w715738 shift w714236 w736458)

private lemma w717578 {R : Type} [CommRing R] (S : Subalgebra R R⸨X⸩) (r : R) (y : S) :
    ((r • y : S) : R⸨X⸩) = r • (y : R⸨X⸩) := by
  ext n
  simp [Algebra.smul_def, HahnSeries.algebraMap_apply']

private lemma w591764 (pl : w953830) {R : Type} [CommRing R] {g m : ℕ} {C : w569116 R g} (hC : C.v225906)
    {p : ℕ → R} (hp : w884527 C p) (a : Fin m → R) : v080867 p (shift C m a) = p m + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C m a = ((⟨C.f m, hmem m⟩ + ∑ j, a j • ⟨C.f j, hmem j⟩ : C.ring) : R⸨X⸩) := by
    simp only [shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, w717578]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul]
  simp only [hχ, hf, smul_eq_mul]

private lemma w443150 {n : ℕ} (x : Fin n → ℂ) : Function.Injective x ↔
    ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (x q.1 - x q.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
  exact ⟨fun h a b hab => h.ne hab, fun h a b hab => by_contra fun w713276 => h a b w713276 hab⟩

private lemma w438753 (e : w900437) (sp : w281528) {g n k : ℕ} {M : v296206 ℂ g n} (hM : M.v225906)
    (hinj : Function.Injective M.val) (hg : 2 * g + 2 ≤ k) : ∃ a' : Fin (k + 1) → ℤ,
      Function.Injective fun i => v080867 (M.val i) (shift M.tow569116 (k + 1) fun j => (a' j : ℂ)) := by
  let L : Fin n → Fin n → MvPolynomial (Fin (k + 1)) ℂ := fun i j =>
    MvPolynomial.C (M.val i (k + 1) - M.val j (k + 1)) +
      ∑ l : Fin (k + 1), MvPolynomial.C (M.val i l - M.val j l) * MvPolynomial.X l
  have hL : ∀ x i j, MvPolynomial.eval x (L i j) =
      (M.val i (k + 1) - M.val j (k + 1)) + ∑ l : Fin (k + 1), (M.val i l - M.val j l) * x l := by
    intro x i j
    simp [L]
  have w107972 : ∀ (x : Fin (k + 1) → ℂ) i,
      v080867 (M.val i) (shift M.tow569116 (k + 1) x) = M.val i (k + 1) + ∑ l, x l * M.val i l :=
    fun x i => w591764 e.points hM.1 (hM.2 i) x
  have w713276 : ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), L q.1 q.2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    rintro ⟨i, j⟩ hq w579418
    have hij : i ≠ j := (Finset.mem_filter.1 hq).2
    have h0 : M.val i (k + 1) - M.val j (k + 1) = 0 := by
      have := hL 0 i j
      simp only [w579418, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hl : ∀ l : Fin (k + 1), M.val i l = M.val j l := by
      intro l
      have := hL (Pi.single l 1) i j
      simp only [w579418, map_zero, h0, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.1 this.symm)
    have hp := (e.points ℂ g M.tow569116 hM.1).2
    obtain ⟨χ, hχ⟩ := (hp _ (hM.2 i)).1
    obtain ⟨χ', hχ'⟩ := (hp _ (hM.2 j)).1
    have hf := (hp _ (hM.2 i)).2.1
    have hf' := (hp _ (hM.2 j)).2.1
    have w898761 : χ = χ' := (sp g k M.tow569116 hM.1 hg).1 χ χ' fun l y hy => by
      rw [hχ, hχ', hy, hf, hf']
      exact hl ⟨l, by omega⟩
    refine hij (hinj (funext fun l => ?_))
    have hmem : M.f l ∈ M.ring := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [← hf, ← hf']
    exact (hχ ⟨_, hmem⟩).symm.trans ((congrArg (fun χ₀ => χ₀ ⟨_, hmem⟩) w898761).trans (hχ' ⟨_, hmem⟩))
  obtain ⟨a', ha'⟩ := w742786.w710509 w713276
  refine ⟨a', (w443150 _).2 ?_⟩
  rw [MvPolynomial.eval_prod] at ha'
  convert ha' using 2 with q
  rw [hL, w107972, w107972, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

theorem w583213 : w024539 := by
  intro e w785716 w309973 sp w113447 g n k d R _ _ _ _ M hM hS hinj hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have w167635 : ∀ i (ρ : R →+* ℂ), w884527 (M.tow569116.map ρ) (ρ ∘ M.val i) ∧
      ∀ y, v080867 (ρ ∘ M.val i) (y.map ρ) = ρ (v080867 (M.val i) y) :=
    fun i ρ => ((e.points R g M.tow569116 hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ ρ
  have hV : ∀ ρ : R →+* ℂ, (M.map ρ).v225906 :=
    fun ρ => ⟨((e.w357698 g R M.tow569116 hM.1).2.2.2.2 ℂ ρ).1, fun i => (w167635 i ρ).1⟩
  have w800729 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ),
      shift (M.map ρ).tow569116 m (fun j => (b j : ℂ)) = (shift M.tow569116 m fun j => (b j : R)).map ρ := by
    intro ρ m b
    show shift (M.tow569116.map ρ) m _ = _
    rw [← w742786.w939556]
    simp only [map_intCast]
  have w012739 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ) i,
      v080867 ((M.map ρ).val i) (shift (M.map ρ).tow569116 m (fun j => (b j : ℂ))) =
        ρ (v080867 (M.val i) (shift M.tow569116 m fun j => (b j : R))) := by
    intro ρ m b i
    rw [w800729]
    exact (w167635 i ρ).2 _
  obtain ⟨ι, hι⟩ := w742786.w610061 R
  have w063662 : Function.Injective (M.map ι).val := fun i j h => hinj (funext fun l => hι (congrFun h l))
  obtain ⟨a', ha'⟩ := w438753 (k := k) e sp (hV ι) w063662 (by omega)
  obtain ⟨Q, w307765, hQ⟩ := w113447 g n k d (M.map ι) (fun j => (a' j : ℂ)) (hV ι) hg hd
  obtain ⟨a, ha⟩ := w742786.w710509 w307765
  have w121828 : ∀ ρ : R →+* ℂ, ∃ w : w490443 k d n,
      w996808 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) w ∧
      (∀ v, w996808 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) v → v = w) ∧
      ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 := by
    intro ρ
    obtain ⟨w, w318888, w836062, hw₁, hw₂, hw₃, hw⟩ := w309973 g n k d Unit ⊤ (M.map ρ).w658876 (fun _ => M.map ρ) (fun _ j => (a j : ℂ))
      (fun _ j => (a' j : ℂ)) hk hg' hd (fun _ => ⟨hV ρ, rfl⟩) (fun _ => Algebra.mem_top)
      (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top)
    exact ⟨w (), ((hw ()).1 _).2 rfl, fun v w573381 => ((hw ()).1 v).1 w573381, fun i => ((hw ()).2.2 i).1⟩
  obtain ⟨c, hc, H⟩ := e.w547350 g k d hk hd
  obtain ⟨φ, hφ, w584886⟩ := e.w357698.w083346 hM.1 hg' fun j => (a j : R)
  obtain ⟨f, hf, hfm⟩ := e.w357698.w083346 hM.1 (hg'.trans k.le_succ) fun j => (a' j : R)
  obtain ⟨w164545, D, hD⟩ := H R M.tow569116 φ.1 f.1 hM.1 φ.2 f.2 w584886 hfm
  obtain ⟨hsep, w253885⟩ := w742786.w307017 D d
  obtain ⟨Θ, hΘ⟩ := w785716 k hk
  obtain ⟨T, hT⟩ : ∃ T : Fin n → R, T = fun i => v080867 (M.val i) (shift M.tow569116 k fun j => (a j : R)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → R, Y = fun i => v080867 (M.val i) (shift M.tow569116 (k + 1) fun j => (a' j : R)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : R, h = hsep * (∏ i, MvPolynomial.aeval (fun o : Option (v167553 k) => o.elim (T i) w164545) Θ) *
      (∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (T q.1 - T q.2)) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (Y q.1 - Y q.2) := ⟨_, rfl⟩
  have key : ∀ (ρ : R →+* ℂ) (u : w490443 k d n), w996808 (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) u →
      (ρ h ≠ 0 ↔ (v730958 u.1.2).Separable ∧ (∀ i, (u.1.F (u.2 i).1).Separable) ∧
        Function.Injective (fun i => (u.2 i).1) ∧ Function.Injective (fun i => (u.2 i).2)) := by
    intro ρ u hu
    have hfst : (fun i => (u.2 i).1) = fun i => ρ (T i) := funext fun i => by
      rw [hu.2 i, hT]
      exact w012739 ρ k a i
    have hsnd : (fun i => (u.2 i).2) = fun i => ρ (Y i) := funext fun i => by
      rw [hu.2 i, hY]
      exact w012739 ρ (k + 1) a' i
    obtain ⟨φ', hφ', w167866⟩ := e.w357698.w083346 (hV ρ).1 hg' fun j => (a j : ℂ)
    obtain ⟨f', hf', w778739⟩ := e.w357698.w083346 (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
    have w618899 := hu.1 φ' f' hφ' hf'
    obtain ⟨v, w573381, w806057, w889214⟩ := hD ρ φ' f' (by rw [hφ', w800729, hφ]) (by rw [hf', w800729, hf])
    have hA := e.w340082.1 g _ (hV ρ).1
    have h1 : u.1.1 = ρ ∘ w164545 :=
      ((e.w474180 _ g k φ' f' hA hk w167866 w778739).2.1.unique w618899.2.2.1 w573381.2.2.1).trans w806057
    have h2 : v730958 u.1.2 = v730958 v.2 := (e.w670793 _ g k φ' f' hA hk w167866 w778739).1.unique
      ⟨w714236 _, w618899.2.2.2⟩ ⟨w714236 _, w573381.2.2.2⟩
    have hs : (v730958 u.1.2).Separable ↔ ρ hsep ≠ 0 := by
      rw [h2]
      exact w253885 ρ c _ (Int.cast_ne_zero.2 hc) (w714236 _) (w736458 _) w889214
    have hθ : (∀ i, (u.1.F (u.2 i).1).Separable) ↔
        ∏ i, ρ (MvPolynomial.aeval (fun o : Option (v167553 k) => o.elim (T i) w164545) Θ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      refine forall_congr' fun i => ?_
      have w013825 : ρ (MvPolynomial.aeval (fun o : Option (v167553 k) => o.elim (T i) w164545) Θ) =
          MvPolynomial.aeval (fun o : Option (v167553 k) => o.elim (ρ (T i)) (ρ ∘ w164545)) Θ := by
        refine (MvPolynomial.comp_aeval_apply _ ρ.toIntAlgHom Θ).trans (congrArg (MvPolynomial.aeval · Θ) ?_)
        funext o
        cases o <;> rfl
      rw [← hΘ d u.1 (u.2 i).1, congrFun hfst i, h1, w013825]
      simp
    rw [hfst, hsnd, w443150, w443150, hs, hθ, hh]
    simp only [map_mul, map_prod, map_sub, mul_ne_zero_iff, and_assoc]
  have w886568 : ι h ≠ 0 := by
    obtain ⟨w, hw, -, -⟩ := w121828 ι
    have w926297 := (hQ (fun j => (a j : ℂ)) w ha hw).2.2 ⟨hS ℂ ι hι, w063662⟩
    have hY' : (fun i => (w.2 i).2) = fun i =>
        v080867 ((M.map ι).val i) (shift (M.map ι).tow569116 (k + 1) fun j => (a' j : ℂ)) :=
      funext fun i => by rw [hw.2 i]
    exact (key ι w hw).2 ⟨w926297.1.2, fun i => (w926297.2.1 i).2.1, w926297.2.2, hY' ▸ ha'⟩
  refine ⟨a, a', h, fun h0 => w886568 (by rw [h0, map_zero]), fun ρ u hρ hu => ?_⟩
  obtain ⟨hs, hF, h1, h2⟩ := (key ρ u hu).1 hρ
  obtain ⟨w, -, hwu, w432456⟩ := w121828 ρ
  obtain rfl := hwu u hu
  obtain ⟨φ', hφ', w167866⟩ := e.w357698.w083346 (hV ρ).1 hg' fun j => (a j : ℂ)
  obtain ⟨f', hf', -⟩ := e.w357698.w083346 (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
  have w618899 := hu.1 φ' f' hφ' hf'
  have hA := e.w340082.1 g _ (hV ρ).1
  exact ⟨⟨(e.w173104 _ g k d φ' f' u.1 hA hk w618899).2.1 hs, fun i => ⟨mem_univ _, hF i, w432456 i⟩, h1⟩, h2⟩

end w439130.w705092.w494574.w570755
