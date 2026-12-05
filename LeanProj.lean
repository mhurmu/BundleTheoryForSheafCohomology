import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.Refinements

open CategoryTheory CategoryTheory.Limits

-- universe v u

-- local notation:80 g " ⊚ " f:80 => CategoryTheory.CategoryStruct.comp f g    -- type as \oo

-- variable {C : Type u} [Category.{v} C] [Preadditive C]

-- theorem kernel_mono {X Y K : C} (f : X ⟶ Y) (k : K ⟶ X) (w : k ≫ f = 0)
--     (hk : IsLimit (KernelFork.ofι k w)) : Mono k := by
--     constructor
--     intro Z g h eq1
--     apply Fork.IsLimit.hom_ext hk eq1

-- theorem cokernel_epi {X Y Q : C} (f : X ⟶ Y) (q : Y ⟶ Q) (w : f ≫ q = 0)
--     (hq : IsColimit (CokernelCofork.ofπ q w)) : Epi q := by
--     constructor
--     intro Z g h eq1
--     apply Cofork.IsColimit.hom_ext hq eq1

variable {C : Type u} [Category.{v} C] [Abelian C]

theorem four_lemma
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (f₃ : A₃ ⟶ A₄)
    (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) (g₃ : B₃ ⟶ B₄)
    -- vertical maps
    (α₁ : A₁ ⟶ B₁) (α₂ : A₂ ⟶ B₂) (α₃ : A₃ ⟶ B₃) (α₄ : A₄ ⟶ B₄)
    -- squares commute
    (s₁ : f₁ ≫ α₂ = α₁ ≫ g₁) (s₂ : f₂ ≫ α₃ = α₂ ≫ g₂) (s₃ : f₃ ≫ α₄ = α₃ ≫ g₃)
    -- rows are complexes...
    (wf₁ : f₁ ≫ f₂ = 0) (wf₂ : f₂ ≫ f₃ = 0)
    (wg₁ : g₁ ≫ g₂ = 0) (wg₂ : g₂ ≫ g₃ = 0)
    -- ...and exact at the three middle spots
    (_ef₁ : (ShortComplex.mk f₁ f₂ wf₁).Exact) (ef₂ : (ShortComplex.mk f₂ f₃ wf₂).Exact)
    (eg₁ : (ShortComplex.mk g₁ g₂ wg₁).Exact) (_eg₂ : (ShortComplex.mk g₂ g₃ wg₂).Exact)
    -- the hypotheses on the vertical maps
    [h₁ : Epi α₁] [h₂ : IsIso α₂] [h₄ : Mono α₄] : Mono α₃ := by
    constructor
    intro M m1 m2 eq1
    have h0: (m1 - m2) ≫  α₃ = 0 := by simp [eq1]
    have eq2: m1 ≫ α₃ ≫ g₃ = m2 ≫ α₃ ≫ g₃ := by
        rw[← Category.assoc]
        rw[eq1]
        rw[Category.assoc]
    have eq3: m1 ≫ f₃ ≫ α₄ = m2 ≫ f₃ ≫ α₄ := by simp [eq2, s₃]
    have eq4: m1 ≫ f₃ = m2 ≫ f₃ := by
        apply (cancel_mono α₄).mp
        simp only [Category.assoc]
        exact eq3
    have eq5: (m1 - m2) ≫ f₃ = 0 := by simp [eq4]
    obtain ⟨M', π, hπ, l1, hl1⟩ :=  ef₂.exact_up_to_refinements (m1 - m2) eq5
    have eq6: (l1 ≫ α₂) ≫ g₂ = 0 := by
        rw[Category.assoc,← s₂,← Category.assoc, ← hl1,Category.assoc]
        exact (comp_eq_zero_iff_of_epi π).mpr h0
    obtain ⟨M'',π₂,hπ₂,l2,hl2⟩  := eg₁.exact_up_to_refinements (l1≫α₂) eq6
    obtain ⟨M''',π₃,hπ₃,l3,hl3⟩ := surjective_up_to_refinements_of_epi α₁ l2
    have eq7: l3 ≫ f₁ ≫ f₂ = π₃ ≫ π₂ ≫ π ≫ (m1-m2) := by
        simp only [hl1]
        nth_rewrite 2[← Category.id_comp f₂]
        rw[← IsIso.hom_inv_id α₂]
        nth_rewrite 4[← Category.assoc]
        nth_rewrite 3[← Category.assoc]
        nth_rewrite 4[← Category.assoc]
        nth_rewrite 3[← Category.assoc]
        simp only [hl2]
        nth_rewrite 2[← Category.assoc]
        nth_rewrite 2[← Category.assoc]
        nth_rewrite 2[← Category.assoc]
        simp only [hl3]
        nth_rewrite 3[Category.assoc]
        rw[← s₁]
        simp
    rw[wf₁,comp_zero] at eq7
    have eq8: π₃ ≫ π₂ ≫ π ≫ (m1-m2) = 0 := by rw[← eq7]
    have eq9: π₂ ≫ π ≫ (m1-m2) = 0 := by
        apply zero_of_epi_comp π₃ eq8
    have eq10: π ≫ (m1-m2) = 0 := by
        apply zero_of_epi_comp π₂ eq9
    have eq11: (m1-m2) = 0 := by
        apply zero_of_epi_comp π eq10
    apply sub_eq_zero.mp at eq11
    exact eq11

theorem five_lemma
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    -- rows
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (f₃ : A₃ ⟶ A₄) (f₄ : A₄ ⟶ A₅)
    (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) (g₃ : B₃ ⟶ B₄) (g₄ : B₄ ⟶ B₅)
    -- vertical maps
    (α₁ : A₁ ⟶ B₁) (α₂ : A₂ ⟶ B₂) (α₃ : A₃ ⟶ B₃) (α₄ : A₄ ⟶ B₄) (α₅ : A₅ ⟶ B₅)
    -- squares commute
    (s₁ : f₁ ≫ α₂ = α₁ ≫ g₁) (s₂ : f₂ ≫ α₃ = α₂ ≫ g₂)
    (s₃ : f₃ ≫ α₄ = α₃ ≫ g₃) (s₄ : f₄ ≫ α₅ = α₄ ≫ g₄)
    -- rows are complexes...
    (wf₁ : f₁ ≫ f₂ = 0) (wf₂ : f₂ ≫ f₃ = 0) (wf₃ : f₃ ≫ f₄ = 0)
    (wg₁ : g₁ ≫ g₂ = 0) (wg₂ : g₂ ≫ g₃ = 0) (wg₃ : g₃ ≫ g₄ = 0)
    -- ...and exact at the three middle spots
    (ef₁ : (ShortComplex.mk f₁ f₂ wf₁).Exact) (ef₂ : (ShortComplex.mk f₂ f₃ wf₂).Exact)
    (ef₃ : (ShortComplex.mk f₃ f₄ wf₃).Exact)
    (eg₁ : (ShortComplex.mk g₁ g₂ wg₁).Exact) (eg₂ : (ShortComplex.mk g₂ g₃ wg₂).Exact)
    (eg₃ : (ShortComplex.mk g₃ g₄ wg₃).Exact)
    -- the hypotheses on the vertical maps
    [h₁ : Epi α₁] [h₂ : IsIso α₂] [h₄ : IsIso α₄] [h₅ : Mono α₅] :
    IsIso α₃ := by
    have step1 : Mono α₃ := by
        apply four_lemma f₁ f₂ f₃ g₁ g₂ g₃ α₁ α₂ α₃ α₄ s₁ s₂ s₃ wf₁ wf₂ wg₁ wg₂ ef₁ ef₂ eg₁ eg₂
    have step2 : Mono α₃.op := by
        apply four_lemma g₄.op g₃.op g₂.op f₄.op f₃.op f₂.op α₅.op α₄.op α₃.op α₂.op _ _ _ _ _ _ _ _ _ _ _
        apply symm
        simpa using congrArg Quiver.Hom.op s₄
        apply symm
        simpa using congrArg Quiver.Hom.op s₃
        apply symm
        simpa using congrArg Quiver.Hom.op s₂
        rw[← op_comp, wg₃]
        simp
        rw[← op_comp, wg₂]
        simp
        rw[← op_comp, wf₃]
        simp
        rw[← op_comp, wf₂]
        simp
        exact eg₃.op
        exact eg₂.op
        exact ef₃.op
        exact ef₂.op
    have step3: Epi α₃ := by
        exact (op_mono_iff α₃).mp step2
    exact isIso_of_mono_of_epi α₃
