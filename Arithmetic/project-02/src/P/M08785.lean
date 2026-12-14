import P.M16564
import P.M24114
import P.M38201
import P.M53823
import P.M60709
import P.M46351
import P.M30736

open w403962.v724242
namespace w595962.w325710

open v531393 Finset Module

variable {n : ℕ} {K : w158202} {β : Basis (Fin n) ℚ K}

theorem w808594 {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (w507421 f)} {κ : Fin n →
    w507421 f}
    {L : Finset (w702225 n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : w440208 K,
      w807485 (x.2.2.v377247 β) A →
      (v379283 Z κ q d x y ↔ w807485 (y.2.2.v377247 β) A)) (A : w440208 K) :
    ((∃ x ∈ L, w807485 (x.2.2.v377247 β) A) → ∃ w ∈ w813658 Z κ q d L, w807485 (w.v377247 β) A) ∧
      ∀ w ∈ w813658 Z κ q d L, ∀ w' ∈ w813658 Z κ q d L, w807485 (w.v377247 β) A →
        w807485 (w'.v377247 β) A → w = w' := by
  classical
  simp only [w813658, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | w807485 (x.2.2.v377247 β) A} (·.2.2.v994059) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact w363232.w942507 ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem w832239 (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (v994059 β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : w073910 (fun _ => b + n) D)
    (w253013 : w591331 (fun _ => b + n) Q W) (hg : g ≤ b) (hν : w175247 T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (w289046 g q d).factorial = k)
    (hH : W ν k + 2 * w019135 g k ^ 2 = H) {out}
      (eq : w409779 (w465648 T δ g k q d H (w929288 T H)) = out) :
    (∀ w ∈ out, ∃ A : w440208 K, w752377 A = g ∧ w085875 b (v994059 β δ) A ∧
      w807485 (w.v377247 β) A) ∧ ∀ A : w440208 K,
      (w752377 A = g → w085875 b (v994059 β δ) A → ∃ w ∈ out, w807485 (w.v377247 β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, w807485 (w.v377247 β) A → w807485 (w'.v377247 β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := w149701 (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (w020446 table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    w054667 (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ w158024 table)
    (fun p _ ι l => (w454943 table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, w175247]
    omega
  have w739387 := (w662437 table).trans hν.le
  have above {A : w440208 K} (good : w085875 b (v994059 β δ) A) : w205631 (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (w454943 table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have w688782 (x) (hx : x ∈ w979313 g k κ q T δ H (w929288 T H) ζ) :
    ∃ (c : _) (A : w440208 K), x.v005351 φ β c ∧
      c.v225906 K ν ∧ c.w514595 (φ ζ) q (w289046 g q d) ∧ c.w012522 A ∧ w752377 A = g ∧
        w085875 b (v994059 β δ) A :=
    have ⟨c, w994966, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, w561058, _⟩ := valid.w539331
    ⟨c, A, w994966, valid, deep, w561058, dim, dim.trans_le hg,
      (w080024 int valid nine w561058).1 ⟨two, three⟩⟩
  have key := w808594 (β := β) (Z := v248950 f (w929288 T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, w994966, valid, deep, a, -, good⟩ := w688782 x hx
    obtain ⟨c', B₀, w715274, valid', w137332, a', -⟩ := w688782 y hy
    have i := w994966.2.2 A₀ a
    have i' := w715274.2.2 B₀ a'
    exact (real.w891283 hκ w994966 w715274).trans ⟨fun l =>
      (i'.w206666 (w247456 K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep w137332 a a' l)).w206666 (p.w563291 i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg w739387 (hg.trans le_self_add) (above good) valid valid' deep w137332 a a'
          ((p'.w206666 (i.w563291 p)).w563291 i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, w994966, -, -, a, dim, good⟩ := w688782 x (mem_filter.1 hx).1
    exact ⟨A, dim, good, w994966.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      w253013 K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg w739387 (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (w080024 int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem w211716 : w978373 := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : w179268 (b + n) ν (w385343 (b + n) ν (w072227 e C (b + n))) :=
    w952553 (w796635 h) (w429577 e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    w832239 table δ₀ int (w710885 s).w572609 (w943316 s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (w892730 _ _) rfl rfl rfl
      rfl
  simp only [w174425, w252253, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.w563291 a).v896824.trans (i.v896824.trans (b.w563291 p').v896824)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.w206666 i)

end w595962.w325710
