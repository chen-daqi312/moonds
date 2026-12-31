// Sentence: navtree.css gives the side navigation a 300px width; tabs.css sizes tab rows 13px,
// 10px, 9px; search.css fits the 116px search field with its 20px margin and 4px padding
// inside the 170px box.
#include "check.hpp"
#include "moonds/docs/doc_site.hpp"
using namespace moonds::docs;

static_assert(kCssHandleWidth == kHandleWidth, "script and style sheet agree on the handle");
static_assert(contentMargin(kSideNavWidth) == 306, "default margin 306px");
static_assert(searchFieldFits(kSearchBox), "search field fits");

int main() {
    CHECK(kSideNavWidth == 300);
    CHECK(kTabFont[0] == 13 && kTabFont[1] == 10 && kTabFont[2] == 9);
    CHECK(kTabFont[0] > kTabFont[1] && kTabFont[1] > kTabFont[2]);
    CHECK(kSearchBox.box == 170 && kSearchBox.field == 116);
    CHECK(kSearchBox.marginLeft == 20 && kSearchBox.paddingLeft == 4);
    CHECK(kSearchBox.field + kSearchBox.marginLeft + kSearchBox.paddingLeft == 140);
    CHECK(!searchFieldFits(SearchBox{130, 116, 20, 4}));
    DONE();
}
