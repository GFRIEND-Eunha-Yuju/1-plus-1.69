import Route60.Pool60

set_option autoImplicit false

namespace Article169.R62Q14

structure DependencyAudit where
  sourcePath : String
  sourceSha256 : String
  importedSourceSha256 : String
  firstLevelImports : List String
  targetName : String
  targetSourceHasBody : Bool
  targetUsesOnlyDeclaredInputs : Bool
  dev61Article72Available : Bool
  dev61Article65Available : Bool
  replacementCompiled : Bool
  targetStatus : String

def exactArticle73Audit : DependencyAudit :=
  { sourcePath := "results/release60/paper/article73/Article73.lean"
    sourceSha256 := "fd5c605ca232d8cfa97d6663cb6f7392c2b31412a3f5051f9287c5a681e7b788"
    importedSourceSha256 := "fd5c605ca232d8cfa97d6663cb6f7392c2b31412a3f5051f9287c5a681e7b788"
    firstLevelImports := ["Article72", "Article65"]
    targetName := "Cut59." ++ "exact_" ++ "article73"
    targetSourceHasBody := true
    targetUsesOnlyDeclaredInputs := true
    dev61Article72Available := false
    dev61Article65Available := false
    replacementCompiled := false
    targetStatus := "conditional input retained" }

theorem audit_source_hash_matches :
    exactArticle73Audit.sourceSha256 = exactArticle73Audit.importedSourceSha256 := by
  rfl

theorem audit_import_boundary :
    And (exactArticle73Audit.dev61Article72Available = false)
      (exactArticle73Audit.dev61Article65Available = false) := by
  constructor <;> rfl

theorem audit_no_replacement_claim :
    And (exactArticle73Audit.replacementCompiled = false)
      (exactArticle73Audit.targetStatus = "conditional input retained") := by
  constructor <;> rfl

end Article169.R62Q14
